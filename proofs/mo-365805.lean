-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_365805

namespace OMA_mo_365805_Proof

open Real MeasureTheory intervalIntegral

/-! ### Section 1: Elementary calculus and real inequalities -/

private lemma hasDerivAt_congr {f : ℝ → ℝ} {a b x : ℝ} (h : HasDerivAt f a x) (heq : a = b) :
    HasDerivAt f b x :=
  heq ▸ h

private lemma arctan_le_self {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  by_cases h0 : x = 0
  · subst h0; simp
  have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt (fun s => s - Real.arctan s) (1 - 1 / (1 + t ^ 2)) t := by
    intro t _
    exact (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
  have hmono : MonotoneOn (fun s => s - Real.arctan s) (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
      have h1 : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith
      have h2 : 1 / (1 + t ^ 2) ≤ 1 := by rw [one_div]; exact inv_le_one_of_one_le₀ h1
      linarith
  have hle := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  simp only [Real.arctan_zero, sub_zero] at hle
  linarith

private lemma arctan_div_self_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.arctan y / y ≤ Real.arctan x / x := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have haux : ∀ t : ℝ, 0 ≤ t → t / (1 + t ^ 2) ≤ Real.arctan t := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simp
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt (fun u => Real.arctan u - u / (1 + u ^ 2))
          (2 * s ^ 2 / (1 + s ^ 2) ^ 2) s := by
      intro s _
      have hd1 : HasDerivAt Real.arctan (1 / (1 + s ^ 2)) s := Real.hasDerivAt_arctan s
      have hden : 1 + s ^ 2 ≠ 0 := by positivity
      have hd2 : HasDerivAt (fun u => u / (1 + u ^ 2))
          ((1 * (1 + s ^ 2) - s * (2 * s)) / (1 + s ^ 2) ^ 2) s :=
        hasDerivAt_congr ((hasDerivAt_id s).div ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_pow 2 s)) hden)
          (by simp only [id_eq]; ring)
      exact hasDerivAt_congr (hd1.sub hd2) (by
        have hden2 : (1 + s ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden
        rw [eq_div_iff hden2, sub_mul, div_mul_cancel₀ _ hden2]
        rw [show (1 + s ^ 2) ^ 2 = (1 + s ^ 2) * (1 + s ^ 2) by ring, ← mul_assoc, one_div_mul_cancel hden]
        ring)
    have hmono : MonotoneOn (fun u => Real.arctan u - u / (1 + u ^ 2)) (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · exact fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hderiv s (interior_subset hs)).deriv]
        positivity
    have hle := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    simp only [Real.arctan_zero, zero_div, sub_zero] at hle
    linarith
  have hderiv : ∀ s ∈ Set.Icc x y,
      HasDerivAt (fun u => Real.arctan u / u)
        ((s / (1 + s ^ 2) - Real.arctan s) / s ^ 2) s := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hx hs.1
    have h1 := (Real.hasDerivAt_arctan s).div (hasDerivAt_id s) hs_pos.ne'
    exact hasDerivAt_congr h1 (by
      simp only [id_eq]
      ring)
  have hanti : AntitoneOn (fun u => Real.arctan u / u) (Set.Icc x y) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc x y)
    · exact fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hx (interior_subset hs).1
      rw [(hderiv s (interior_subset hs)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (haux s hs_pos.le)) (sq_nonneg s)
  exact hanti (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy) hxy

private noncomputable def gFn (u : ℝ) : ℝ :=
  1 + Real.sqrt u * Real.arctan (Real.sqrt u)

private noncomputable def gpFn (u : ℝ) : ℝ :=
  if u = 0 then 1 else (Real.arctan (Real.sqrt u) / Real.sqrt u + 1 / (1 + u)) / 2

private lemma gpFn_le_one {u : ℝ} (hu : 0 ≤ u) : gpFn u ≤ 1 := by
  unfold gpFn
  split_ifs with h0
  · exact le_rfl
  · have hpos : 0 < u := lt_of_le_of_ne hu (Ne.symm h0)
    have hsq : 0 < Real.sqrt u := Real.sqrt_pos.mpr hpos
    have h1 : Real.arctan (Real.sqrt u) / Real.sqrt u ≤ 1 :=
      (div_le_one hsq).mpr (arctan_le_self hsq.le)
    have h2 : 1 / (1 + u) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith

private lemma gpFn_antitone {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : gpFn v ≤ gpFn u := by
  by_cases hu0 : u = 0
  · subst hu0
    simpa [gpFn] using gpFn_le_one huv
  have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  have hvpos : 0 < v := lt_of_lt_of_le hupos huv
  simp only [gpFn, hupos.ne', hvpos.ne', ↓reduceIte]
  have h1 : Real.arctan (Real.sqrt v) / Real.sqrt v ≤ Real.arctan (Real.sqrt u) / Real.sqrt u :=
    arctan_div_self_antitone (Real.sqrt_pos.mpr hupos) (Real.sqrt_le_sqrt huv)
  have h2 : 1 / (1 + v) ≤ 1 / (1 + u) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith

private lemma hasDerivAt_gFn {u : ℝ} (hu : 0 < u) : HasDerivAt gFn (gpFn u) u := by
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := Real.hasDerivAt_sqrt hu.ne'
  have hat : HasDerivAt (fun t => Real.arctan (Real.sqrt t))
      ((1 / (1 + (Real.sqrt u) ^ 2)) * (1 / (2 * Real.sqrt u))) u :=
    (Real.hasDerivAt_arctan (Real.sqrt u)).comp u hsq
  have hprod := hsq.mul hat
  have hfull := (hasDerivAt_const u (1 : ℝ)).add hprod
  unfold gFn
  exact hasDerivAt_congr hfull (by
    simp only [gpFn, hu.ne', ↓reduceIte]
    rw [Real.sq_sqrt hu.le]
    have hr : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
    have h2r : 2 * Real.sqrt u ≠ 0 := mul_ne_zero two_ne_zero hr
    have hrr : Real.sqrt u * (1 / (2 * Real.sqrt u)) = 1 / 2 := by
      rw [eq_div_iff two_ne_zero]
      have hrew : Real.sqrt u * (1 / (2 * Real.sqrt u)) * 2 = (2 * Real.sqrt u) / (2 * Real.sqrt u) := by ring
      rw [hrew, div_self h2r]
    have hterm1 : 1 / (2 * Real.sqrt u) * Real.arctan (Real.sqrt u) = (Real.arctan (Real.sqrt u) / Real.sqrt u) / 2 := by
      rw [eq_div_iff two_ne_zero, eq_div_iff hr]
      have hrew : 1 / (2 * Real.sqrt u) * Real.arctan (Real.sqrt u) * 2 * Real.sqrt u =
          ((2 * Real.sqrt u) / (2 * Real.sqrt u)) * Real.arctan (Real.sqrt u) := by ring
      rw [hrew, div_self h2r, one_mul]
    have hterm2 : Real.sqrt u * ((1 / (1 + u)) * (1 / (2 * Real.sqrt u))) = (1 / (1 + u)) / 2 := by
      have hrew : Real.sqrt u * ((1 / (1 + u)) * (1 / (2 * Real.sqrt u))) =
          (Real.sqrt u * (1 / (2 * Real.sqrt u))) * (1 / (1 + u)) := by ring
      rw [hrew, hrr]; ring
    rw [zero_add, hterm1, hterm2]; ring)

private lemma gFn_continuousOn : ContinuousOn gFn (Set.Ici 0) := by
  unfold gFn
  fun_prop

private lemma gFn_tangent {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    gFn v ≤ gFn u + gpFn u * (v - u) := by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · have hcont : ContinuousOn gFn (Set.Icc u v) :=
      gFn_continuousOn.mono (fun x hx => le_trans hu hx.1)
    have hdiff : ∀ x ∈ Set.Ioo u v, HasDerivAt gFn (gpFn x) x :=
      fun x hx => hasDerivAt_gFn (lt_of_le_of_lt hu hx.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope gFn gpFn hlt hcont hdiff
    have hanti : gpFn c ≤ gpFn u := gpFn_antitone hu hc.1.le
    have hsub : 0 < v - u := sub_pos.mpr hlt
    have hmul : gFn v - gFn u = gpFn c * (v - u) := by
      rw [hslope, div_mul_cancel₀ _ hsub.ne']
    nlinarith
  · simp
  · have hcont : ContinuousOn gFn (Set.Icc v u) :=
      gFn_continuousOn.mono (fun x hx => le_trans hv hx.1)
    have hdiff : ∀ x ∈ Set.Ioo v u, HasDerivAt gFn (gpFn x) x :=
      fun x hx => hasDerivAt_gFn (lt_of_le_of_lt hv hx.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope gFn gpFn hgt hcont hdiff
    have hanti : gpFn u ≤ gpFn c := gpFn_antitone (le_trans hv hc.1.le) hc.2.le
    have hsub : 0 < u - v := sub_pos.mpr hgt
    have hmul : gFn u - gFn v = gpFn c * (u - v) := by
      rw [hslope, div_mul_cancel₀ _ hsub.ne']
    nlinarith

private lemma gFn_sub_one_sub_mul_gpFn_le {u : ℝ} (hu : 0 ≤ u) :
    gFn u - 1 - u * gpFn u ≤ (1 / 2) * (u / (1 + u)) * (gFn u - 1) := by
  by_cases hu0 : u = 0
  · subst hu0; simp [gFn, gpFn]
  have hpos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hpos
  have hat_le : Real.arctan (Real.sqrt u) ≤ Real.sqrt u := arctan_le_self hsq_pos.le
  have h1u : 0 < 1 + u := by linarith
  simp only [gFn, gpFn, hpos.ne', ↓reduceIte]
  have hmul : u * (Real.arctan (Real.sqrt u) / Real.sqrt u) = Real.sqrt u * Real.arctan (Real.sqrt u) := by
    have hsq2 : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu
    calc u * (Real.arctan (Real.sqrt u) / Real.sqrt u)
        = (Real.sqrt u * Real.sqrt u) * (Real.arctan (Real.sqrt u) / Real.sqrt u) := by rw [hsq2]
      _ = Real.sqrt u * Real.arctan (Real.sqrt u) * (Real.sqrt u / Real.sqrt u) := by ring
      _ = Real.sqrt u * Real.arctan (Real.sqrt u) := by rw [div_self hsq_pos.ne', mul_one]
  have h_id : 1 + Real.sqrt u * Real.arctan (Real.sqrt u) - 1 -
      u * ((Real.arctan (Real.sqrt u) / Real.sqrt u + 1 / (1 + u)) / 2) =
      (Real.sqrt u * Real.arctan (Real.sqrt u) - u / (1 + u)) / 2 := by
    have hdist : u * ((Real.arctan (Real.sqrt u) / Real.sqrt u + 1 / (1 + u)) / 2) =
        (u * (Real.arctan (Real.sqrt u) / Real.sqrt u) + u / (1 + u)) / 2 := by ring
    rw [hdist, hmul]; ring
  rw [h_id]
  have hsq2 : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu
  have hstep : Real.sqrt u * Real.arctan (Real.sqrt u) ≤ u := by nlinarith
  have hkey : (Real.sqrt u * Real.arctan (Real.sqrt u) - u / (1 + u)) * (1 + u) ≤
      u * (Real.sqrt u * Real.arctan (Real.sqrt u)) := by
    have hdiv : u / (1 + u) * (1 + u) = u := div_mul_cancel₀ u h1u.ne'
    nlinarith
  have hkey2 : Real.sqrt u * Real.arctan (Real.sqrt u) - u / (1 + u) ≤
      (u / (1 + u)) * (Real.sqrt u * Real.arctan (Real.sqrt u)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1u]
    exact hkey
  linarith

private lemma one_add_mul_arctan_le_sqrt {x : ℝ} (hx : 0 ≤ x) :
    1 + x * Real.arctan x ≤ Real.sqrt (1 + (247 / 100 : ℝ) * x ^ 2) := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  set θ := Real.arctan x
  have hθ_pos : 0 < θ := Real.arctan_pos.mpr hx_pos
  have hθ_lt : θ < π / 2 := Real.arctan_lt_pi_div_two x
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith)
  have htan : Real.tan θ = x := Real.tan_arctan x
  -- Prove q(t) = (pi^2/4 - t^2) sin t - 2 t cos t >= 0 on [0, pi/2]
  have hpi_gt : (3 : ℝ) < π := Real.pi_gt_three
  have hpi_lt : π < 3.1416 := Real.pi_lt_d4
  have hc_pos : 0 < π ^ 2 / 4 - 2 := by nlinarith
  set t0 := Real.sqrt (π ^ 2 / 4 - 2)
  have ht0_pos : 0 < t0 := Real.sqrt_pos.mpr hc_pos
  have ht0_sq : t0 ^ 2 = π ^ 2 / 4 - 2 := Real.sq_sqrt hc_pos.le
  have ht0_lt : t0 < π / 2 := by
    have hsq_lt : t0 ^ 2 < (π / 2) ^ 2 := by rw [ht0_sq]; nlinarith
    nlinarith [Real.pi_pos]
  let qf : ℝ → ℝ := fun t => (π ^ 2 / 4 - t ^ 2) * Real.sin t - 2 * t * Real.cos t
  have hq_deriv : ∀ t : ℝ, HasDerivAt qf ((π ^ 2 / 4 - 2 - t ^ 2) * Real.cos t) t := by
    intro t
    have h1 : HasDerivAt (fun s => π ^ 2 / 4 - s ^ 2) (-(2 * t)) t :=
      hasDerivAt_congr ((hasDerivAt_const t (π ^ 2 / 4)).sub (hasDerivAt_pow 2 t)) (by ring)
    have h2 := h1.mul (Real.hasDerivAt_sin t)
    have h3 : HasDerivAt (fun s => 2 * s) 2 t :=
      hasDerivAt_congr ((hasDerivAt_id t).const_mul (2 : ℝ)) (by ring)
    have h4 := h3.mul (Real.hasDerivAt_cos t)
    exact hasDerivAt_congr (h2.sub h4) (by ring)
  have hq_nonneg : 0 ≤ qf θ := by
    by_cases hle : θ ≤ t0
    · have hmono : MonotoneOn qf (Set.Icc 0 t0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t0)
        · exact fun t _ => (hq_deriv t).continuousAt.continuousWithinAt
        · exact fun t _ => (hq_deriv t).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_subset ht
          rw [(hq_deriv t).deriv]
          have hct : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht'.1, Real.pi_pos], by linarith [ht'.2, ht0_lt]⟩
          have htsq : t ^ 2 ≤ t0 ^ 2 := by nlinarith [ht'.1, ht'.2]
          nlinarith [ht0_sq]
      have h0 := hmono (Set.left_mem_Icc.mpr ht0_pos.le) ⟨hθ_pos.le, hle⟩ hθ_pos.le
      simp only [qf, Real.sin_zero, mul_zero, zero_mul, sub_zero] at h0
      exact h0
    · push Not at hle
      have hanti : AntitoneOn qf (Set.Icc t0 (π / 2)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc t0 (π / 2))
        · exact fun t _ => (hq_deriv t).continuousAt.continuousWithinAt
        · exact fun t _ => (hq_deriv t).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_subset ht
          rw [(hq_deriv t).deriv]
          have hct : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht'.1, ht0_pos, Real.pi_pos], ht'.2⟩
          have htsq : t0 ^ 2 ≤ t ^ 2 := by nlinarith [ht'.1, ht0_pos]
          nlinarith [ht0_sq]
      have h1 := hanti ⟨hle.le, hθ_lt.le⟩ (Set.right_mem_Icc.mpr ht0_lt.le) hθ_lt.le
      simp only [qf, Real.cos_pi_div_two, mul_zero, sub_zero] at h1
      have hzero : (π ^ 2 / 4 - (π / 2) ^ 2) * Real.sin (π / 2) = 0 := by ring
      dsimp only [qf]
      linarith
  have hpi2_lt : π ^ 2 / 4 ≤ (247 / 100 : ℝ) := by nlinarith
  have hsq_cos : (Real.cos θ + θ * Real.sin θ) ^ 2 ≤ Real.cos θ ^ 2 + (π ^ 2 / 4) * Real.sin θ ^ 2 := by
    have hq' : 0 ≤ Real.sin θ * qf θ := mul_nonneg hsin_pos.le hq_nonneg
    dsimp only [qf] at hq'
    nlinarith
  have hsin_eq : Real.sin θ = x * Real.cos θ := by
    rw [← htan, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_pos.ne']
  have hsq_x : (1 + x * θ) ^ 2 ≤ 1 + (247 / 100 : ℝ) * x ^ 2 := by
    have h1 : (Real.cos θ) ^ 2 * (1 + x * θ) ^ 2 ≤ (Real.cos θ) ^ 2 * (1 + (π ^ 2 / 4) * x ^ 2) := by
      have hl : (Real.cos θ + θ * Real.sin θ) ^ 2 = (Real.cos θ) ^ 2 * (1 + x * θ) ^ 2 := by
        rw [hsin_eq]; ring
      have hr : Real.cos θ ^ 2 + (π ^ 2 / 4) * Real.sin θ ^ 2 = (Real.cos θ) ^ 2 * (1 + (π ^ 2 / 4) * x ^ 2) := by
        rw [hsin_eq]; ring
      linarith
    have h2 : (1 + x * θ) ^ 2 ≤ 1 + (π ^ 2 / 4) * x ^ 2 := by
      nlinarith [sq_pos_of_pos hcos_pos]
    nlinarith [sq_nonneg x]
  have hlhs_nn : 0 ≤ 1 + x * θ := by positivity
  rw [← Real.sqrt_sq hlhs_nn]
  exact Real.sqrt_le_sqrt hsq_x

private lemma D_add_mul_arctan_mono {D D0 a : ℝ} (hD : 0 < D) (hDD0 : D ≤ D0) (_ha : 0 ≤ a) :
    D + a * Real.arctan (a / D) ≤ D0 + a * Real.arctan (a / D0) := by
  have hderiv : ∀ t ∈ Set.Icc D D0,
      HasDerivAt (fun s => s + a * Real.arctan (a / s)) (t ^ 2 / (t ^ 2 + a ^ 2)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hD ht.1
    have hdiv : HasDerivAt (fun s => a / s) (-a / t ^ 2) t :=
      hasDerivAt_congr ((hasDerivAt_const t a).div (hasDerivAt_id t) ht_pos.ne') (by ring)
    have hat : HasDerivAt (fun s => Real.arctan (a / s)) ((1 / (1 + (a / t) ^ 2)) * (-a / t ^ 2)) t :=
      (Real.hasDerivAt_arctan (a / t)).comp t hdiv
    have hfull := (hasDerivAt_id t).add (hat.const_mul a)
    exact hasDerivAt_congr hfull (by
      have hden : t ^ 2 + a ^ 2 ≠ 0 := by positivity
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht_pos.ne'
      have h1 : 1 + (a / t) ^ 2 = (t ^ 2 + a ^ 2) / t ^ 2 := by
        rw [eq_div_iff ht2, add_mul, one_mul, div_pow, div_mul_cancel₀ _ ht2]
      rw [h1, one_div, inv_div, eq_div_iff hden, add_mul, one_mul]
      have h2 : a * (t ^ 2 / (t ^ 2 + a ^ 2) * (-a / t ^ 2)) * (t ^ 2 + a ^ 2) =
          -(a ^ 2) * (t ^ 2 / t ^ 2) * ((t ^ 2 + a ^ 2) / (t ^ 2 + a ^ 2)) := by ring
      rw [h2, div_self ht2, div_self hden]
      ring)
  have hmono : MonotoneOn (fun s => s + a * Real.arctan (a / s)) (Set.Icc D D0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc D D0)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
      positivity
  exact hmono (Set.left_mem_Icc.mpr hDD0) (Set.right_mem_Icc.mpr hDD0) hDD0

/-! ### Section 2: Trigonometric and Poisson Mobius integrals -/

private lemma cos_pi_div_two_add' (x : ℝ) : Real.cos (π / 2 + x) = -Real.sin x := by
  rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring

private lemma sin_pi_div_two_add' (x : ℝ) : Real.sin (π / 2 + x) = Real.cos x := by
  rw [Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring

private lemma exists_cos_sin_of_sq_add_sq {x y M : ℝ} (hM : 0 < M) (hsq : x ^ 2 + y ^ 2 = M ^ 2) :
    ∃ θ : ℝ, x = M * Real.cos θ ∧ y = M * Real.sin θ := by
  have hxm1 : -1 ≤ x / M := by
    rw [le_div_iff₀ hM]; nlinarith [sq_nonneg y]
  have hxp1 : x / M ≤ 1 := by
    rw [div_le_iff₀ hM]; nlinarith [sq_nonneg y]
  set α := Real.arccos (x / M)
  have hcos : Real.cos α = x / M := Real.cos_arccos hxm1 hxp1
  have hsin_sq : (Real.sin α) ^ 2 = (y / M) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq α
    rw [hcos] at h1
    have h2 : (x / M) ^ 2 + (y / M) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, hsq, div_self (pow_ne_zero 2 hM.ne')]
    linarith
  have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  by_cases hy : 0 ≤ y
  · refine ⟨α, ?_, ?_⟩
    · rw [hcos, mul_comm, div_mul_cancel₀ _ hM.ne']
    · have hsin_eq : Real.sin α = y / M := by
        have hyn : 0 ≤ y / M := div_nonneg hy hM.le
        nlinarith
      rw [hsin_eq, mul_comm, div_mul_cancel₀ _ hM.ne']
  · push Not at hy
    refine ⟨-α, ?_, ?_⟩
    · rw [Real.cos_neg, hcos, mul_comm, div_mul_cancel₀ _ hM.ne']
    · have hsin_eq : Real.sin α = -(y / M) := by
        have hyn : 0 ≤ -(y / M) := by
          have : y / M < 0 := div_neg_of_neg_of_pos hy hM
          linarith
        nlinarith
      rw [Real.sin_neg, hsin_eq, neg_neg, mul_comm, div_mul_cancel₀ _ hM.ne']

private lemma integral_abs_cos_two_pi :
    ∫ φ in (0 : ℝ)..(2 * π), |Real.cos φ| = 4 := by
  have hcont : Continuous (fun φ : ℝ => |Real.cos φ|) := continuous_abs.comp Real.continuous_cos
  have h1 : ∫ φ in (0 : ℝ)..(π / 2), |Real.cos φ| = 1 := by
    have heq : Set.EqOn (fun φ => |Real.cos φ|) Real.cos (Set.uIcc 0 (π / 2)) := by
      intro φ hφ
      rw [Set.uIcc_of_le (by positivity)] at hφ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩)
    rw [intervalIntegral.integral_congr heq, integral_cos]
    simp
  have h2 : ∫ φ in (π / 2)..(3 * π / 2), |Real.cos φ| = 2 := by
    have heq : Set.EqOn (fun φ => |Real.cos φ|) (fun φ => -Real.cos φ) (Set.uIcc (π / 2) (3 * π / 2)) := by
      intro φ hφ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hφ
      apply abs_of_nonpos
      have hshift : Real.cos φ = -Real.cos (φ - π) := by
        rw [Real.cos_sub_pi]; ring
      rw [hshift]
      have hnn : 0 ≤ Real.cos (φ - π) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
      linarith
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_neg, integral_cos]
    have hs3 : Real.sin (3 * π / 2) = -1 := by
      have : 3 * π / 2 = π / 2 + π := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hs3, Real.sin_pi_div_two]
    norm_num
  have h3 : ∫ φ in (3 * π / 2)..(2 * π), |Real.cos φ| = 1 := by
    have heq : Set.EqOn (fun φ => |Real.cos φ|) Real.cos (Set.uIcc (3 * π / 2) (2 * π)) := by
      intro φ hφ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hφ
      apply abs_of_nonneg
      have hshift : Real.cos φ = Real.cos (φ - 2 * π) := by
        rw [Real.cos_sub_two_pi]
      rw [hshift]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], by linarith [hφ.2, Real.pi_pos]⟩
    rw [intervalIntegral.integral_congr heq, integral_cos]
    have hs3 : Real.sin (3 * π / 2) = -1 := by
      have : 3 * π / 2 = π / 2 + π := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [Real.sin_two_pi, hs3]
    norm_num
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun φ => |Real.cos φ|) volume a b :=
    fun a b => hcont.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (π / 2)) (hint (π / 2) (2 * π)),
      ← intervalIntegral.integral_add_adjacent_intervals (hint (π / 2) (3 * π / 2)) (hint (3 * π / 2) (2 * π)),
      h1, h2, h3]
  norm_num

private lemma sqrt_eq_integral_abs_cos_sin (x y : ℝ) :
    Real.sqrt (x ^ 2 + y ^ 2) = (1 / 4) * ∫ φ in (0 : ℝ)..(2 * π), |x * Real.cos φ + y * Real.sin φ| := by
  by_cases h0 : x ^ 2 + y ^ 2 = 0
  · have hx : x = 0 := by nlinarith
    have hy : y = 0 := by nlinarith
    subst hx; subst hy; simp
  have hM_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h0))
  set M := Real.sqrt (x ^ 2 + y ^ 2)
  have hM_sq : x ^ 2 + y ^ 2 = M ^ 2 := (Real.sq_sqrt (by positivity)).symm
  obtain ⟨θ, hx, hy⟩ := exists_cos_sin_of_sq_add_sq hM_pos hM_sq
  have hrew : (fun φ => |x * Real.cos φ + y * Real.sin φ|) = fun φ => M * |Real.cos (φ - θ)| := by
    funext φ
    rw [hx, hy]
    have h1 : M * Real.cos θ * Real.cos φ + M * Real.sin θ * Real.sin φ = M * Real.cos (φ - θ) := by
      rw [Real.cos_sub]; ring
    rw [h1, abs_mul, abs_of_pos hM_pos]
  rw [hrew, intervalIntegral.integral_const_mul]
  have hper : Function.Periodic (fun t => |Real.cos t|) (2 * π) := by
    intro t; simp [Real.cos_add_two_pi]
  have hshift : ∫ φ in (0 : ℝ)..(2 * π), |Real.cos (φ - θ)| = ∫ φ in (0 : ℝ)..(2 * π), |Real.cos φ| := by
    rw [intervalIntegral.integral_comp_sub_right (fun t => |Real.cos t|) θ]
    have h2 : ∫ t in (0 - θ)..(2 * π - θ), |Real.cos t| = ∫ t in (-θ)..(-θ + 2 * π), |Real.cos t| := by
      congr 1 <;> ring
    rw [h2, hper.intervalIntegral_add_eq (-θ) 0]
    simp
  rw [hshift, integral_abs_cos_two_pi]
  ring

private lemma integral_abs_add_mul_cos_two_pi {α M : ℝ} (hα : 0 ≤ α) (hαM : α < M) :
    ∫ b in (0 : ℝ)..(2 * π), |α + M * Real.cos b| =
      4 * (Real.sqrt (M ^ 2 - α ^ 2) + α * Real.arctan (α / Real.sqrt (M ^ 2 - α ^ 2))) := by
  have hM_pos : 0 < M := lt_of_le_of_lt hα hαM
  have hL2_pos : 0 < M ^ 2 - α ^ 2 := by nlinarith
  set L := Real.sqrt (M ^ 2 - α ^ 2)
  have hL_pos : 0 < L := Real.sqrt_pos.mpr hL2_pos
  have hL_sq : L ^ 2 = M ^ 2 - α ^ 2 := Real.sq_sqrt hL2_pos.le
  set γ := Real.arctan (α / L)
  have hγ_nn : 0 ≤ γ := Real.arctan_nonneg.mpr (div_nonneg hα hL_pos.le)
  have hγ_lt : γ < π / 2 := Real.arctan_lt_pi_div_two _
  have hsq_den : Real.sqrt (1 + (α / L) ^ 2) = M / L := by
    have h1 : 1 + (α / L) ^ 2 = (M / L) ^ 2 := by
      rw [div_pow, div_pow, eq_div_iff (pow_ne_zero 2 hL_pos.ne'), add_mul, one_mul,
        div_mul_cancel₀ _ (pow_ne_zero 2 hL_pos.ne')]
      linarith
    rw [h1, Real.sqrt_sq (div_nonneg hM_pos.le hL_pos.le)]
  have hcosγ : Real.cos γ = L / M := by
    rw [Real.cos_arctan, hsq_den, one_div, inv_div]
  have hsinγ : Real.sin γ = α / M := by
    rw [Real.sin_arctan, hsq_den, div_eq_div_iff (div_ne_zero hM_pos.ne' hL_pos.ne') hM_pos.ne']
    ring
  have hα_eq : α = M * Real.sin γ := by rw [hsinγ, mul_comm, div_mul_cancel₀ _ hM_pos.ne']
  have hL_eq : L = M * Real.cos γ := by rw [hcosγ, mul_comm, div_mul_cancel₀ _ hM_pos.ne']
  have hcont : Continuous (fun b : ℝ => |α + M * Real.cos b|) :=
    continuous_abs.comp (continuous_const.add (continuous_const.mul Real.continuous_cos))
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t => |α + M * Real.cos t|) volume a b :=
    fun a b => hcont.intervalIntegrable a b
  set b1 := π / 2 + γ
  set b2 := 3 * π / 2 - γ
  have hb1_eq : b1 = π / 2 + γ := rfl
  have hb2_eq : b2 = 3 * π / 2 - γ := rfl
  have hI1 : ∫ b in (0 : ℝ)..b1, |α + M * Real.cos b| = α * b1 + M * Real.cos γ := by
    have heq : Set.EqOn (fun b => |α + M * Real.cos b|) (fun b => α + M * Real.cos b) (Set.uIcc 0 b1) := by
      intro b hb
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hb
      apply abs_of_nonneg
      rw [hα_eq]
      have hcb : -Real.sin γ ≤ Real.cos b := by
        have h1 : Real.cos b1 = -Real.sin γ := cos_pi_div_two_add' γ
        rw [← h1]
        exact Real.strictAntiOn_cos.antitoneOn ⟨hb.1, by linarith [hb.2]⟩ ⟨by linarith [Real.pi_pos], by linarith⟩ hb.2
      nlinarith
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) b1, HasDerivAt (fun s => α * s + M * Real.sin s) (α + M * Real.cos t) t :=
      fun t _ => hasDerivAt_congr (((hasDerivAt_id t).const_mul α).add ((Real.hasDerivAt_sin t).const_mul M)) (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.add (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _)]
    simp only [mul_zero, Real.sin_zero, add_zero, sub_zero, b1, sin_pi_div_two_add']
  have hI2 : ∫ b in b1..b2, |α + M * Real.cos b| = -α * (b2 - b1) + 2 * M * Real.cos γ := by
    have heq : Set.EqOn (fun b => |α + M * Real.cos b|) (fun b => -(α + M * Real.cos b)) (Set.uIcc b1 b2) := by
      intro b hb
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hb
      apply abs_of_nonpos
      rw [hα_eq]
      have hcb : Real.cos b ≤ -Real.sin γ := by
        by_cases hpi : b ≤ π
        · have h1 : Real.cos b1 = -Real.sin γ := cos_pi_div_two_add' γ
          rw [← h1]
          exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by linarith [Real.pi_pos, hb.1], hpi⟩ hb.1
        · push Not at hpi
          have h1 : Real.cos (2 * π - b2) = -Real.sin γ := by
            have : 2 * π - b2 = π / 2 + γ := by dsimp [b2]; ring
            rw [this, cos_pi_div_two_add']
          have h2 : Real.cos b = Real.cos (2 * π - b) := by
            rw [Real.cos_two_pi_sub]
          rw [h2, ← h1]
          exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith⟩
            ⟨by linarith [hb.2, Real.pi_pos], by linarith⟩ (by linarith [hb.2])
      nlinarith
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ t ∈ Set.uIcc b1 b2, HasDerivAt (fun s => -(α * s + M * Real.sin s)) (-(α + M * Real.cos t)) t :=
      fun t _ => hasDerivAt_congr ((((hasDerivAt_id t).const_mul α).add ((Real.hasDerivAt_sin t).const_mul M)).neg) (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.add (continuous_const.mul Real.continuous_cos)).neg.intervalIntegrable _ _)]
    have hs1 : Real.sin b1 = Real.cos γ := sin_pi_div_two_add' γ
    have hs2 : Real.sin b2 = -Real.cos γ := by
      have : b2 = (π / 2 - γ) + π := by dsimp [b2]; ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two_sub]
    rw [hs1, hs2]
    ring
  have hI3 : ∫ b in b2..(2 * π), |α + M * Real.cos b| = α * (2 * π - b2) + M * Real.cos γ := by
    have heq : Set.EqOn (fun b => |α + M * Real.cos b|) (fun b => α + M * Real.cos b) (Set.uIcc b2 (2 * π)) := by
      intro b hb
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hb
      apply abs_of_nonneg
      rw [hα_eq]
      have hcb : -Real.sin γ ≤ Real.cos b := by
        have h1 : Real.cos (2 * π - b2) = -Real.sin γ := by
          have : 2 * π - b2 = π / 2 + γ := by dsimp [b2]; ring
          rw [this, cos_pi_div_two_add']
        have h2 : Real.cos b = Real.cos (2 * π - b) := by rw [Real.cos_two_pi_sub]
        rw [h2, ← h1]
        exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hb.2], by linarith [hb.1, Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith [hb.1])
      nlinarith
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ t ∈ Set.uIcc b2 (2 * π), HasDerivAt (fun s => α * s + M * Real.sin s) (α + M * Real.cos t) t :=
      fun t _ => hasDerivAt_congr (((hasDerivAt_id t).const_mul α).add ((Real.hasDerivAt_sin t).const_mul M)) (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.add (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _)]
    have hs2 : Real.sin b2 = -Real.cos γ := by
      have : b2 = (π / 2 - γ) + π := by dsimp [b2]; ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two_sub]
    rw [Real.sin_two_pi, hs2]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 b1) (hint b1 (2 * π)),
      ← intervalIntegral.integral_add_adjacent_intervals (hint b1 b2) (hint b2 (2 * π)),
      hI1, hI2, hI3]
  dsimp only [b1, b2]
  rw [hL_eq]
  ring

private lemma integral_abs_add_cos_sin_two_pi {A0 A1 A2 : ℝ} (hgt : A0 ^ 2 < A1 ^ 2 + A2 ^ 2) :
    ∫ b in (0 : ℝ)..(2 * π), |A0 + A1 * Real.cos b + A2 * Real.sin b| =
      4 * (Real.sqrt (A1 ^ 2 + A2 ^ 2 - A0 ^ 2) +
        |A0| * Real.arctan (|A0| / Real.sqrt (A1 ^ 2 + A2 ^ 2 - A0 ^ 2))) := by
  have hM2_pos : 0 < A1 ^ 2 + A2 ^ 2 := lt_of_le_of_lt (sq_nonneg A0) hgt
  set M := Real.sqrt (A1 ^ 2 + A2 ^ 2)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr hM2_pos
  have hM_sq : A1 ^ 2 + A2 ^ 2 = M ^ 2 := (Real.sq_sqrt hM2_pos.le).symm
  obtain ⟨θ, hA1, hA2⟩ := exists_cos_sin_of_sq_add_sq hM_pos hM_sq
  have hrew : (fun b => |A0 + A1 * Real.cos b + A2 * Real.sin b|) = fun b => |A0 + M * Real.cos (b - θ)| := by
    funext b
    rw [hA1, hA2]
    have h1 : A0 + M * Real.cos θ * Real.cos b + M * Real.sin θ * Real.sin b = A0 + M * Real.cos (b - θ) := by
      rw [Real.cos_sub]; ring
    rw [h1]
  rw [hrew]
  have hper : Function.Periodic (fun t => |A0 + M * Real.cos t|) (2 * π) := by
    intro t; simp [Real.cos_add_two_pi]
  have hshift : ∫ b in (0 : ℝ)..(2 * π), |A0 + M * Real.cos (b - θ)| =
      ∫ b in (0 : ℝ)..(2 * π), |A0 + M * Real.cos b| := by
    rw [intervalIntegral.integral_comp_sub_right (fun t => |A0 + M * Real.cos t|) θ]
    have h2 : ∫ t in (0 - θ)..(2 * π - θ), |A0 + M * Real.cos t| =
        ∫ t in (-θ)..(-θ + 2 * π), |A0 + M * Real.cos t| := by
      congr 1 <;> ring
    rw [h2, hper.intervalIntegral_add_eq (-θ) 0]
    simp
  rw [hshift]
  have hαM : |A0| < M := by
    have h1 : |A0| ^ 2 < M ^ 2 := by rw [sq_abs, ← hM_sq]; exact hgt
    nlinarith [abs_nonneg A0]
  have habs_eq : ∫ b in (0 : ℝ)..(2 * π), |A0 + M * Real.cos b| =
      ∫ b in (0 : ℝ)..(2 * π), abs (|A0| + M * Real.cos b) := by
    by_cases hA0 : 0 ≤ A0
    · simp [abs_of_nonneg hA0]
    · push Not at hA0
      rw [abs_of_neg hA0]
      have hper2 : Function.Periodic (fun t => |-A0 + M * Real.cos t|) (2 * π) := by
        intro t; simp [Real.cos_add_two_pi]
      have hneg : (fun b => |A0 + M * Real.cos b|) = fun b => |-A0 + M * Real.cos (b + π)| := by
        funext b
        rw [Real.cos_add_pi, ← abs_neg]
        congr 1; ring
      rw [hneg, intervalIntegral.integral_comp_add_right (fun t => |-A0 + M * Real.cos t|) π]
      have h2 : ∫ t in (0 + π)..(2 * π + π), |-A0 + M * Real.cos t| =
          ∫ t in π..(π + 2 * π), |-A0 + M * Real.cos t| := by
        congr 1 <;> ring
      rw [h2, hper2.intervalIntegral_add_eq π 0]
      simp
  rw [habs_eq, integral_abs_add_mul_cos_two_pi (abs_nonneg A0) hαM]
  simp only [hM_sq, sq_abs]

private lemma poisson_mobius_integral {ρ c0 c1 c2 : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hgt : c0 ^ 2 < c1 ^ 2 + c2 ^ 2) :
    ∫ a in (0 : ℝ)..(2 * π), |c0 + c1 * Real.cos a + c2 * Real.sin a| /
        (1 + ρ ^ 2 - 2 * ρ * Real.cos a) ^ 2 =
      (4 / (1 - ρ ^ 2) ^ 2) *
        (Real.sqrt (c1 ^ 2 + c2 ^ 2 - c0 ^ 2) +
          (|c0 * (1 + ρ ^ 2) + 2 * ρ * c1| / (1 - ρ ^ 2)) *
            Real.arctan ((|c0 * (1 + ρ ^ 2) + 2 * ρ * c1| / (1 - ρ ^ 2)) /
              Real.sqrt (c1 ^ 2 + c2 ^ 2 - c0 ^ 2))) := by
  let ψ : ℝ → ℝ := fun b => b - 2 * Real.arctan (ρ * Real.sin b / (1 + ρ * Real.cos b))
  have hden1 : ∀ b : ℝ, 0 < 1 + ρ * Real.cos b := by
    intro b; nlinarith [Real.neg_one_le_cos b]
  have hden2 : ∀ b : ℝ, 0 < 1 + 2 * ρ * Real.cos b + ρ ^ 2 := by
    intro b
    have h1 := Real.neg_one_le_cos b
    have h2 : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith only [hρ0, h1, h2]
  have hψ_deriv : ∀ b : ℝ, HasDerivAt ψ ((1 - ρ ^ 2) / (1 + 2 * ρ * Real.cos b + ρ ^ 2)) b := by
    intro b
    have hd1 : 1 + ρ * Real.cos b ≠ 0 := (hden1 b).ne'
    have hu : HasDerivAt (fun t => ρ * Real.sin t / (1 + ρ * Real.cos t))
        ((ρ * Real.cos b * (1 + ρ * Real.cos b) - ρ * Real.sin b * (-ρ * Real.sin b)) /
          (1 + ρ * Real.cos b) ^ 2) b := by
      have hnum : HasDerivAt (fun t => ρ * Real.sin t) (ρ * Real.cos b) b :=
        (Real.hasDerivAt_sin b).const_mul ρ
      have hden : HasDerivAt (fun t => 1 + ρ * Real.cos t) (-ρ * Real.sin b) b :=
        hasDerivAt_congr ((hasDerivAt_const b (1 : ℝ)).add ((Real.hasDerivAt_cos b).const_mul ρ)) (by ring)
      exact hnum.div hden hd1
    have hat := (Real.hasDerivAt_arctan _).comp b hu
    have hfull := (hasDerivAt_id b).sub (hat.const_mul (2 : ℝ))
    have hsc := Real.sin_sq_add_cos_sq b
    have hsin2 : Real.sin b ^ 2 = 1 - Real.cos b ^ 2 := by linarith [hsc]
    set d1 := 1 + ρ * Real.cos b
    set d2 := 1 + 2 * ρ * Real.cos b + ρ ^ 2
    have hd1_ne : d1 ≠ 0 := (hden1 b).ne'
    have hd2_ne : d2 ≠ 0 := (hden2 b).ne'
    have h1u : 1 + (ρ * Real.sin b / d1) ^ 2 = d2 / d1 ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hd1_ne), add_mul, one_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hd1_ne)]
      dsimp only [d1, d2]; rw [mul_pow, hsin2]; ring
    exact hasDerivAt_congr hfull (by
      rw [h1u]
      field_simp [hd1_ne, hd2_ne]
      dsimp only [d1, d2]
      rw [hsin2]; ring)
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ2pi : ψ (2 * π) = 2 * π := by simp [ψ]
  have hcos2_atan : ∀ u : ℝ, Real.cos (2 * Real.arctan u) = (1 - u ^ 2) / (1 + u ^ 2) := by
    intro u
    rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have h1u : 1 + u ^ 2 ≠ 0 := by positivity
    rw [eq_div_iff h1u, sub_mul, mul_assoc (2 : ℝ), div_mul_cancel₀ _ h1u]
    ring
  have hsin2_atan : ∀ u : ℝ, Real.sin (2 * Real.arctan u) = 2 * u / (1 + u ^ 2) := by
    intro u
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have h1u : 0 < 1 + u ^ 2 := by positivity
    have hsq : Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + u ^ 2) = 1 + u ^ 2 := Real.mul_self_sqrt h1u.le
    calc 2 * (u / Real.sqrt (1 + u ^ 2)) * (1 / Real.sqrt (1 + u ^ 2))
        = 2 * u / (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + u ^ 2)) := by ring
      _ = 2 * u / (1 + u ^ 2) := by rw [hsq]
  have hcos_ψ : ∀ b : ℝ, Real.cos (ψ b) = ((1 + ρ ^ 2) * Real.cos b + 2 * ρ) / (1 + 2 * ρ * Real.cos b + ρ ^ 2) := by
    intro b
    set d1 := 1 + ρ * Real.cos b
    set d2 := 1 + 2 * ρ * Real.cos b + ρ ^ 2
    set u := ρ * Real.sin b / d1
    change Real.cos (b - 2 * Real.arctan u) = _
    rw [Real.cos_sub, hcos2_atan u, hsin2_atan u]
    have hd1 : d1 ≠ 0 := (hden1 b).ne'
    have hd2 : d2 ≠ 0 := (hden2 b).ne'
    have hsc := Real.sin_sq_add_cos_sq b
    have hsin2 : Real.sin b ^ 2 = 1 - Real.cos b ^ 2 := by linarith [hsc]
    have h1u_eq : 1 + u ^ 2 = d2 / d1 ^ 2 := by
      dsimp only [u]
      rw [eq_div_iff (pow_ne_zero 2 hd1), add_mul, one_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hd1)]
      dsimp only [d1, d2]; rw [mul_pow, hsin2]; ring
    have h1u_sub : 1 - u ^ 2 = (d1 ^ 2 - ρ ^ 2 * Real.sin b ^ 2) / d1 ^ 2 := by
      dsimp only [u]
      rw [eq_div_iff (pow_ne_zero 2 hd1), sub_mul, one_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hd1)]
      ring
    rw [h1u_sub, h1u_eq]
    dsimp only [u]
    field_simp [hd1, hd2]
    dsimp only [d1, d2]
    rw [hsin2]; ring
  have hsin_ψ : ∀ b : ℝ, Real.sin (ψ b) = (1 - ρ ^ 2) * Real.sin b / (1 + 2 * ρ * Real.cos b + ρ ^ 2) := by
    intro b
    set d1 := 1 + ρ * Real.cos b
    set d2 := 1 + 2 * ρ * Real.cos b + ρ ^ 2
    set u := ρ * Real.sin b / d1
    change Real.sin (b - 2 * Real.arctan u) = _
    rw [Real.sin_sub, hcos2_atan u, hsin2_atan u]
    have hd1 : d1 ≠ 0 := (hden1 b).ne'
    have hd2 : d2 ≠ 0 := (hden2 b).ne'
    have hsc := Real.sin_sq_add_cos_sq b
    have hsin2 : Real.sin b ^ 2 = 1 - Real.cos b ^ 2 := by linarith [hsc]
    have h1u_eq : 1 + u ^ 2 = d2 / d1 ^ 2 := by
      dsimp only [u]
      rw [eq_div_iff (pow_ne_zero 2 hd1), add_mul, one_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hd1)]
      dsimp only [d1, d2]; rw [mul_pow, hsin2]; ring
    have h1u_sub : 1 - u ^ 2 = (d1 ^ 2 - ρ ^ 2 * Real.sin b ^ 2) / d1 ^ 2 := by
      dsimp only [u]
      rw [eq_div_iff (pow_ne_zero 2 hd1), sub_mul, one_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hd1)]
      ring
    rw [h1u_sub, h1u_eq]
    dsimp only [u]
    field_simp [hd1, hd2]
    dsimp only [d1, d2]
    rw [hsin2]; ring
  let f : ℝ → ℝ := fun a => |c0 + c1 * Real.cos a + c2 * Real.sin a| / (1 + ρ ^ 2 - 2 * ρ * Real.cos a) ^ 2
  have hf_cont : Continuous f := by
    apply Continuous.div
    · exact continuous_abs.comp ((continuous_const.add (continuous_const.mul Real.continuous_cos)).add
        (continuous_const.mul Real.continuous_sin))
    · exact (continuous_const.sub (continuous_const.mul Real.continuous_cos)).pow 2
    · intro a
      have h1 := Real.cos_le_one a
      have h2 : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (by linarith)
      have hpos : 0 < 1 + ρ ^ 2 - 2 * ρ * Real.cos a := by nlinarith only [hρ0, h1, h2]
      positivity
  have hψ'_cont : Continuous (fun b => (1 - ρ ^ 2) / (1 + 2 * ρ * Real.cos b + ρ ^ 2)) := by
    apply Continuous.div continuous_const
    · exact (continuous_const.add (continuous_const.mul Real.continuous_cos)).add continuous_const
    · intro b; exact (hden2 b).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 2 * π)
    (fun b _ => hψ_deriv b) hψ'_cont.continuousOn hf_cont
  rw [hψ0, hψ2pi] at hsub
  rw [← hsub]
  set A0 := c0 * (1 + ρ ^ 2) + 2 * ρ * c1
  set A1 := 2 * ρ * c0 + (1 + ρ ^ 2) * c1
  set A2 := (1 - ρ ^ 2) * c2
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith only [hρ0, hρ1]
  have hsimp_eq : ∀ b : ℝ, ((1 - ρ ^ 2) / (1 + 2 * ρ * Real.cos b + ρ ^ 2)) * f (ψ b) =
      (1 / (1 - ρ ^ 2) ^ 3) * |A0 + A1 * Real.cos b + A2 * Real.sin b| := by
    intro b
    dsimp only [f]
    rw [hcos_ψ b, hsin_ψ b]
    have hd2_pos : 0 < 1 + 2 * ρ * Real.cos b + ρ ^ 2 := hden2 b
    have hnum_eq : c0 + c1 * (((1 + ρ ^ 2) * Real.cos b + 2 * ρ) / (1 + 2 * ρ * Real.cos b + ρ ^ 2)) +
        c2 * ((1 - ρ ^ 2) * Real.sin b / (1 + 2 * ρ * Real.cos b + ρ ^ 2)) =
        (A0 + A1 * Real.cos b + A2 * Real.sin b) / (1 + 2 * ρ * Real.cos b + ρ ^ 2) := by
      dsimp only [A0, A1, A2]
      rw [eq_div_iff hd2_pos.ne', add_mul, add_mul, mul_assoc c1, div_mul_cancel₀ _ hd2_pos.ne',
          mul_assoc c2, div_mul_cancel₀ _ hd2_pos.ne']
      ring
    have hden_eq : 1 + ρ ^ 2 - 2 * ρ * (((1 + ρ ^ 2) * Real.cos b + 2 * ρ) / (1 + 2 * ρ * Real.cos b + ρ ^ 2)) =
        (1 - ρ ^ 2) ^ 2 / (1 + 2 * ρ * Real.cos b + ρ ^ 2) := by
      rw [eq_div_iff hd2_pos.ne', sub_mul, mul_assoc (2 * ρ), div_mul_cancel₀ _ hd2_pos.ne']
      ring
    rw [hnum_eq, hden_eq, abs_div, abs_of_pos hd2_pos]
    set D2 := 1 + 2 * ρ * Real.cos b + ρ ^ 2
    set w := 1 - ρ ^ 2
    have hD2_ne : D2 ≠ 0 := hd2_pos.ne'
    have hw_ne : w ≠ 0 := h1ρ.ne'
    field_simp [hD2_ne, hw_ne]
  trans (∫ b in (0 : ℝ)..(2 * π), (1 / (1 - ρ ^ 2) ^ 3) * |A0 + A1 * Real.cos b + A2 * Real.sin b|)
  · apply intervalIntegral.integral_congr
    intro b _
    dsimp only [Function.comp_apply]
    rw [mul_comm, hsimp_eq b]
  rw [intervalIntegral.integral_const_mul]
  have hlor : A1 ^ 2 + A2 ^ 2 - A0 ^ 2 = (1 - ρ ^ 2) ^ 2 * (c1 ^ 2 + c2 ^ 2 - c0 ^ 2) := by
    dsimp only [A0, A1, A2]; ring
  have hAgt : A0 ^ 2 < A1 ^ 2 + A2 ^ 2 := by
    have : 0 < (1 - ρ ^ 2) ^ 2 * (c1 ^ 2 + c2 ^ 2 - c0 ^ 2) := by
      apply mul_pos (sq_pos_of_pos h1ρ); linarith
    linarith
  rw [integral_abs_add_cos_sin_two_pi hAgt, hlor,
      Real.sqrt_mul (sq_nonneg (1 - ρ ^ 2)), Real.sqrt_sq h1ρ.le]
  have hdiv_arg : |A0| / ((1 - ρ ^ 2) * Real.sqrt (c1 ^ 2 + c2 ^ 2 - c0 ^ 2)) =
      (|A0| / (1 - ρ ^ 2)) / Real.sqrt (c1 ^ 2 + c2 ^ 2 - c0 ^ 2) := by
    rw [div_div]
  rw [hdiv_arg]
  set w := 1 - ρ ^ 2
  set S := Real.sqrt (c1 ^ 2 + c2 ^ 2 - c0 ^ 2)
  set T := Real.arctan (|A0| / w / S)
  have hw_ne : w ≠ 0 := h1ρ.ne'
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw_ne
  have hw3 : w ^ 3 ≠ 0 := pow_ne_zero 3 hw_ne
  have hL : (1 / w ^ 3) * (4 * (w * S + |A0| * T)) * w ^ 3 = 4 * (w * S + |A0| * T) := by
    rw [mul_right_comm, one_div_mul_cancel hw3, one_mul]
  have hR : (4 / w ^ 2) * (S + |A0| / w * T) * w ^ 3 = 4 * (w * S + |A0| * T) := by
    have h4w : (4 / w ^ 2) * w ^ 3 = 4 * w := by
      rw [show w ^ 3 = w ^ 2 * w by ring, ← mul_assoc, div_mul_cancel₀ _ hw2]
    have hcancel : (4 * w) * (|A0| / w * T) = 4 * (|A0| * T) := by
      rw [mul_assoc (4 : ℝ), ← mul_assoc w, mul_comm w, div_mul_cancel₀ _ hw_ne]
    rw [mul_right_comm, h4w, mul_add, hcancel]; ring
  exact mul_right_cancel₀ hw3 (hL.trans hR.symm)

/-! ### Section 3: Fubini and reduction to radial integral -/

private noncomputable def FInt (R s r a φ : ℝ) : ℝ :=
  |((1 + r ^ 2) * Real.cos (a + s) - 2 * r * R * Real.cos s) * Real.cos φ +
    (1 - r ^ 2) * Real.sin (a + s) * Real.sin φ| /
    (1 + r ^ 2 * R ^ 2 - 2 * r * R * Real.cos a) ^ 2

private noncomputable def IFn (R s φ : ℝ) : ℝ :=
  (1 - R ^ 2) * ∫ r in (0 : ℝ)..1, ∫ a in (0 : ℝ)..(2 * π), FInt R s r a φ

private lemma FInt_den_ge {R r a : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - R) ^ 2 ≤ 1 + r ^ 2 * R ^ 2 - 2 * r * R * Real.cos a := by
  have hc : Real.cos a ≤ 1 := Real.cos_le_one a
  have h1 : (1 - r * R) ^ 2 ≤ 1 + r ^ 2 * R ^ 2 - 2 * r * R * Real.cos a := by
    have hdiff : 1 + r ^ 2 * R ^ 2 - 2 * r * R * Real.cos a - (1 - r * R) ^ 2 = 2 * r * R * (1 - Real.cos a) := by ring
    have hnn : 0 ≤ 2 * r * R * (1 - Real.cos a) := by
      have : 0 ≤ 1 - Real.cos a := by linarith
      positivity
    linarith
  have h2 : 1 - R ≤ 1 - r * R := by nlinarith only [hR0, hr0, hr1]
  have h3 : 0 ≤ 1 - R := by linarith
  nlinarith only [h1, h2, h3]

private lemma abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have hle : ∀ u v : ℝ, u ≤ v → |Real.sin v - Real.sin u| ≤ v - u := by
    intro u v huv
    have hm1 : MonotoneOn (fun t => t - Real.sin t) (Set.Icc u v) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc u v)
      · exact (continuous_id.sub Real.continuous_sin).continuousOn
      · intro t _
        exact ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t)).differentiableAt.differentiableWithinAt
      · intro t _
        have hd : HasDerivAt (fun x => x - Real.sin x) (1 - Real.cos t) t :=
          (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
        rw [hd.deriv]
        have hc := abs_le.mp (Real.abs_cos_le_one t)
        linarith [hc.2]
    have hm2 : MonotoneOn (fun t => t + Real.sin t) (Set.Icc u v) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc u v)
      · exact (continuous_id.add Real.continuous_sin).continuousOn
      · intro t _
        exact ((hasDerivAt_id t).add (Real.hasDerivAt_sin t)).differentiableAt.differentiableWithinAt
      · intro t _
        have hd : HasDerivAt (fun x => x + Real.sin x) (1 + Real.cos t) t :=
          (hasDerivAt_id t).add (Real.hasDerivAt_sin t)
        rw [hd.deriv]
        have hc := abs_le.mp (Real.abs_cos_le_one t)
        linarith [hc.1]
    have h1 : u - Real.sin u ≤ v - Real.sin v := hm1 ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
    have h2 : u + Real.sin u ≤ v + Real.sin v := hm2 ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
    rw [abs_le]
    constructor <;> linarith
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (Real.sin x), abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hle x y hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle y x hyx

private lemma abs_cos_sub_cos_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have hle : ∀ u v : ℝ, u ≤ v → |Real.cos v - Real.cos u| ≤ v - u := by
    intro u v huv
    have hm1 : MonotoneOn (fun t => t - Real.cos t) (Set.Icc u v) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc u v)
      · exact (continuous_id.sub Real.continuous_cos).continuousOn
      · intro t _
        exact ((hasDerivAt_id t).sub (Real.hasDerivAt_cos t)).differentiableAt.differentiableWithinAt
      · intro t _
        have hd : HasDerivAt (fun x => x - Real.cos x) (1 - -Real.sin t) t :=
          (hasDerivAt_id t).sub (Real.hasDerivAt_cos t)
        rw [hd.deriv]
        have hs := abs_le.mp (Real.abs_sin_le_one t)
        linarith [hs.1]
    have hm2 : MonotoneOn (fun t => t + Real.cos t) (Set.Icc u v) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc u v)
      · exact (continuous_id.add Real.continuous_cos).continuousOn
      · intro t _
        exact ((hasDerivAt_id t).add (Real.hasDerivAt_cos t)).differentiableAt.differentiableWithinAt
      · intro t _
        have hd : HasDerivAt (fun x => x + Real.cos x) (1 + -Real.sin t) t :=
          (hasDerivAt_id t).add (Real.hasDerivAt_cos t)
        rw [hd.deriv]
        have hs := abs_le.mp (Real.abs_sin_le_one t)
        linarith [hs.2]
    have h1 : u - Real.cos u ≤ v - Real.cos v := hm1 ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
    have h2 : u + Real.cos u ≤ v + Real.cos v := hm2 ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
    rw [abs_le]
    constructor <;> linarith
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (Real.cos x), abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hle x y hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle y x hyx

private lemma FInt_continuousOn_a_phi {R s r : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Continuous (fun p : ℝ × ℝ => FInt R s r p.1 p.2) := by
  unfold FInt
  apply Continuous.div
  · apply continuous_abs.comp
    fun_prop
  · fun_prop
  · intro p
    have hge := FInt_den_ge (a := p.1) hR0 hR1 hr0 hr1
    have hpos : 0 < 1 + r ^ 2 * R ^ 2 - 2 * r * R * Real.cos p.1 := lt_of_lt_of_le (sq_pos_of_pos (by linarith)) hge
    exact (sq_pos_of_pos hpos).ne'

private lemma FInt_lipschitz {R s a r r' φ φ' : ℝ}
    (hR0 : 0 ≤ R) (hR1 : R < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr0' : 0 ≤ r') (hr1' : r' ≤ 1) :
    |FInt R s r a φ - FInt R s r' a φ'| ≤
      (256 / (1 - R) ^ 8) * |r - r'| + (80 / (1 - R) ^ 8) * |φ - φ'| := by
  unfold FInt
  set N := ((1 + r ^ 2) * Real.cos (a + s) - 2 * r * R * Real.cos s) * Real.cos φ +
      (1 - r ^ 2) * Real.sin (a + s) * Real.sin φ
  set N' := ((1 + r' ^ 2) * Real.cos (a + s) - 2 * r' * R * Real.cos s) * Real.cos φ' +
      (1 - r' ^ 2) * Real.sin (a + s) * Real.sin φ'
  set d := 1 + r ^ 2 * R ^ 2 - 2 * r * R * Real.cos a
  set d' := 1 + r' ^ 2 * R ^ 2 - 2 * r' * R * Real.cos a
  have h1R_pos : 0 < 1 - R := by linarith
  have hd_ge : (1 - R) ^ 2 ≤ d := FInt_den_ge hR0 hR1 hr0 hr1
  have hd'_ge : (1 - R) ^ 2 ≤ d' := FInt_den_ge hR0 hR1 hr0' hr1'
  have hd_pos : 0 < d := lt_of_lt_of_le (sq_pos_of_pos h1R_pos) hd_ge
  have hd'_pos : 0 < d' := lt_of_lt_of_le (sq_pos_of_pos h1R_pos) hd'_ge
  have hca : |Real.cos a| ≤ 1 := Real.abs_cos_le_one a
  have hcas : |Real.cos (a + s)| ≤ 1 := Real.abs_cos_le_one (a + s)
  have hsas : |Real.sin (a + s)| ≤ 1 := Real.abs_sin_le_one (a + s)
  have hcs : |Real.cos s| ≤ 1 := Real.abs_cos_le_one s
  have hcφ : |Real.cos φ| ≤ 1 := Real.abs_cos_le_one φ
  have hsφ : |Real.sin φ| ≤ 1 := Real.abs_sin_le_one φ
  have hcφ' : |Real.cos φ'| ≤ 1 := Real.abs_cos_le_one φ'
  have hsφ' : |Real.sin φ'| ≤ 1 := Real.abs_sin_le_one φ'
  have hd_le : d ≤ 4 := by
    have h1 := (abs_le.mp hca).1
    have hrR : r * R ≤ 1 := by nlinarith [mul_le_mul hr1 hR1.le hR0 zero_le_one]
    have hrR_nn : 0 ≤ r * R := mul_nonneg hr0 hR0
    have hrR2 : r ^ 2 * R ^ 2 ≤ 1 := by
      have : r ^ 2 * R ^ 2 = (r * R) ^ 2 := by ring
      rw [this]; nlinarith only [hrR, hrR_nn]
    have hcos_b : -(2 * (r * R) * Real.cos a) ≤ 2 * (r * R) := by nlinarith only [hrR_nn, h1]
    have hrew : 1 + r ^ 2 * R ^ 2 - 2 * r * R * Real.cos a = 1 + r ^ 2 * R ^ 2 + -(2 * (r * R) * Real.cos a) := by ring
    dsimp only [d]; linarith
  have hd'_le : d' ≤ 4 := by
    have h1 := (abs_le.mp hca).1
    have hrR : r' * R ≤ 1 := by nlinarith [mul_le_mul hr1' hR1.le hR0 zero_le_one]
    have hrR_nn : 0 ≤ r' * R := mul_nonneg hr0' hR0
    have hrR2 : r' ^ 2 * R ^ 2 ≤ 1 := by
      have : r' ^ 2 * R ^ 2 = (r' * R) ^ 2 := by ring
      rw [this]; nlinarith only [hrR, hrR_nn]
    have hcos_b : -(2 * (r' * R) * Real.cos a) ≤ 2 * (r' * R) := by nlinarith only [hrR_nn, h1]
    have hrew : 1 + r' ^ 2 * R ^ 2 - 2 * r' * R * Real.cos a = 1 + r' ^ 2 * R ^ 2 + -(2 * (r' * R) * Real.cos a) := by ring
    dsimp only [d']; linarith
  have hN'_le : |N'| ≤ 5 := by
    dsimp only [N']
    have hA : |(1 + r' ^ 2) * Real.cos (a + s) - 2 * r' * R * Real.cos s| ≤ 4 := by
      calc |(1 + r' ^ 2) * Real.cos (a + s) - 2 * r' * R * Real.cos s|
          ≤ |(1 + r' ^ 2) * Real.cos (a + s)| + |2 * r' * R * Real.cos s| := abs_sub _ _
        _ = (1 + r' ^ 2) * |Real.cos (a + s)| + (2 * r' * R) * |Real.cos s| := by
            have h1 : |(1 + r' ^ 2) * Real.cos (a + s)| = (1 + r' ^ 2) * |Real.cos (a + s)| := by
              rw [abs_mul, abs_of_nonneg (by positivity)]
            have h2 : |2 * r' * R * Real.cos s| = (2 * r' * R) * |Real.cos s| := by
              rw [abs_mul, abs_of_nonneg (by positivity)]
            rw [h1, h2]
        _ ≤ (1 + r' ^ 2) * 1 + (2 * r' * R) * 1 := by
            have h1 := mul_le_mul_of_nonneg_left hcas (by positivity : 0 ≤ 1 + r' ^ 2)
            have h2 := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * r' * R)
            linarith
        _ ≤ 4 := by nlinarith only [hr0', hr1', hR0, hR1]
    have hB : |(1 - r' ^ 2) * Real.sin (a + s)| ≤ 1 := by
      have h1r : 0 ≤ 1 - r' ^ 2 := by nlinarith only [hr0', hr1']
      rw [abs_mul, abs_of_nonneg h1r]
      have h1 := mul_le_mul_of_nonneg_left hsas h1r
      linarith [sq_nonneg r']
    calc |((1 + r' ^ 2) * Real.cos (a + s) - 2 * r' * R * Real.cos s) * Real.cos φ' +
            (1 - r' ^ 2) * Real.sin (a + s) * Real.sin φ'|
        ≤ |((1 + r' ^ 2) * Real.cos (a + s) - 2 * r' * R * Real.cos s) * Real.cos φ'| +
          |(1 - r' ^ 2) * Real.sin (a + s) * Real.sin φ'| := abs_add_le _ _
      _ = |(1 + r' ^ 2) * Real.cos (a + s) - 2 * r' * R * Real.cos s| * |Real.cos φ'| +
          |(1 - r' ^ 2) * Real.sin (a + s)| * |Real.sin φ'| := by rw [abs_mul, abs_mul]
      _ ≤ 4 * 1 + 1 * 1 := by
          have h1 := mul_le_mul hA hcφ' (abs_nonneg _) (by norm_num)
          have h2 := mul_le_mul hB hsφ' (abs_nonneg _) (by norm_num)
          linarith
      _ = 5 := by norm_num
  have hN_diff : |N - N'| ≤ 6 * |r - r'| + 5 * |φ - φ'| := by
    have hsplit : N - N' =
        (((r + r') * Real.cos (a + s) - 2 * R * Real.cos s) * Real.cos φ -
          (r + r') * Real.sin (a + s) * Real.sin φ) * (r - r') +
        ((1 + r' ^ 2) * Real.cos (a + s) - 2 * r' * R * Real.cos s) * (Real.cos φ - Real.cos φ') +
        (1 - r' ^ 2) * Real.sin (a + s) * (Real.sin φ - Real.sin φ') := by
      dsimp only [N, N']; ring
    rw [hsplit]
    have hcoef_r : |((r + r') * Real.cos (a + s) - 2 * R * Real.cos s) * Real.cos φ -
        (r + r') * Real.sin (a + s) * Real.sin φ| ≤ 6 := by
      have ht1 : |(r + r') * Real.cos (a + s) - 2 * R * Real.cos s| ≤ 4 := by
        calc |(r + r') * Real.cos (a + s) - 2 * R * Real.cos s|
            ≤ |(r + r') * Real.cos (a + s)| + |2 * R * Real.cos s| := abs_sub _ _
          _ = (r + r') * |Real.cos (a + s)| + (2 * R) * |Real.cos s| := by
              have h1 : |(r + r') * Real.cos (a + s)| = (r + r') * |Real.cos (a + s)| := by
                rw [abs_mul, abs_of_nonneg (by linarith)]
              have h2 : |2 * R * Real.cos s| = (2 * R) * |Real.cos s| := by
                rw [abs_mul, abs_of_nonneg (by positivity)]
              rw [h1, h2]
          _ ≤ (r + r') * 1 + (2 * R) * 1 := by
              have h1 := mul_le_mul_of_nonneg_left hcas (by linarith : 0 ≤ r + r')
              have h2 := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * R)
              linarith
          _ ≤ 4 := by linarith
      have ht2 : |(r + r') * Real.sin (a + s)| ≤ 2 := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        have h1 := mul_le_mul_of_nonneg_left hsas (by linarith : 0 ≤ r + r')
        linarith
      calc |((r + r') * Real.cos (a + s) - 2 * R * Real.cos s) * Real.cos φ -
              (r + r') * Real.sin (a + s) * Real.sin φ|
          ≤ |((r + r') * Real.cos (a + s) - 2 * R * Real.cos s) * Real.cos φ| +
            |(r + r') * Real.sin (a + s) * Real.sin φ| := abs_sub _ _
        _ = |(r + r') * Real.cos (a + s) - 2 * R * Real.cos s| * |Real.cos φ| +
            |(r + r') * Real.sin (a + s)| * |Real.sin φ| := by rw [abs_mul, abs_mul]
        _ ≤ 4 * 1 + 2 * 1 := by
            have h1 := mul_le_mul ht1 hcφ (abs_nonneg _) (by norm_num)
            have h2 := mul_le_mul ht2 hsφ (abs_nonneg _) (by norm_num)
            linarith
        _ = 6 := by norm_num
    have hcoef_c : |(1 + r' ^ 2) * Real.cos (a + s) - 2 * r' * R * Real.cos s| ≤ 4 := by
      calc |(1 + r' ^ 2) * Real.cos (a + s) - 2 * r' * R * Real.cos s|
          ≤ |(1 + r' ^ 2) * Real.cos (a + s)| + |2 * r' * R * Real.cos s| := abs_sub _ _
        _ = (1 + r' ^ 2) * |Real.cos (a + s)| + (2 * r' * R) * |Real.cos s| := by
            have h1 : |(1 + r' ^ 2) * Real.cos (a + s)| = (1 + r' ^ 2) * |Real.cos (a + s)| := by
              rw [abs_mul, abs_of_nonneg (by positivity)]
            have h2 : |2 * r' * R * Real.cos s| = (2 * r' * R) * |Real.cos s| := by
              rw [abs_mul, abs_of_nonneg (by positivity)]
            rw [h1, h2]
        _ ≤ (1 + r' ^ 2) * 1 + (2 * r' * R) * 1 := by
            have h1 := mul_le_mul_of_nonneg_left hcas (by positivity : 0 ≤ 1 + r' ^ 2)
            have h2 := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * r' * R)
            linarith
        _ ≤ 4 := by nlinarith only [hr0', hr1', hR0, hR1]
    have hcoef_s : |(1 - r' ^ 2) * Real.sin (a + s)| ≤ 1 := by
      have h1r : 0 ≤ 1 - r' ^ 2 := by nlinarith only [hr0', hr1']
      rw [abs_mul, abs_of_nonneg h1r]
      have h1 := mul_le_mul_of_nonneg_left hsas h1r
      linarith [sq_nonneg r']
    have h1 := mul_le_mul_of_nonneg_right hcoef_r (abs_nonneg (r - r'))
    have h2 := mul_le_mul hcoef_c (abs_cos_sub_cos_le φ φ') (abs_nonneg _) (by norm_num)
    have h3 := mul_le_mul hcoef_s (abs_sin_sub_sin_le φ φ') (abs_nonneg _) (by norm_num)
    have htri1 := abs_add_le
      ((((r + r') * Real.cos (a + s) - 2 * R * Real.cos s) * Real.cos φ -
          (r + r') * Real.sin (a + s) * Real.sin φ) * (r - r') +
        ((1 + r' ^ 2) * Real.cos (a + s) - 2 * r' * R * Real.cos s) * (Real.cos φ - Real.cos φ'))
      ((1 - r' ^ 2) * Real.sin (a + s) * (Real.sin φ - Real.sin φ'))
    have htri2 := abs_add_le
      ((((r + r') * Real.cos (a + s) - 2 * R * Real.cos s) * Real.cos φ -
          (r + r') * Real.sin (a + s) * Real.sin φ) * (r - r'))
      (((1 + r' ^ 2) * Real.cos (a + s) - 2 * r' * R * Real.cos s) * (Real.cos φ - Real.cos φ'))
    rw [abs_mul, abs_mul] at htri2
    rw [abs_mul] at htri1
    linarith
  have hd2_diff : |d' ^ 2 - d ^ 2| ≤ 32 * |r - r'| := by
    have hfac : d' ^ 2 - d ^ 2 = (d' + d) * ((2 * R * Real.cos a - (r + r') * R ^ 2) * (r - r')) := by
      dsimp only [d, d']; ring
    rw [hfac, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < d' + d)]
    have hmid : |2 * R * Real.cos a - (r + r') * R ^ 2| ≤ 4 := by
      calc |2 * R * Real.cos a - (r + r') * R ^ 2|
          ≤ |2 * R * Real.cos a| + |(r + r') * R ^ 2| := abs_sub _ _
        _ = (2 * R) * |Real.cos a| + (r + r') * R ^ 2 := by
            have h1 : |2 * R * Real.cos a| = (2 * R) * |Real.cos a| := by
              rw [abs_mul, abs_of_nonneg (by positivity)]
            have h2 : |(r + r') * R ^ 2| = (r + r') * R ^ 2 :=
              abs_of_nonneg (mul_nonneg (by linarith) (sq_nonneg R))
            rw [h1, h2]
        _ ≤ (2 * R) * 1 + (r + r') * R ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left hca (by positivity : 0 ≤ 2 * R)
            linarith
        _ ≤ 4 := by nlinarith only [hR0, hR1, hr0, hr1, hr0', hr1']
    have h1 : (d' + d) * |2 * R * Real.cos a - (r + r') * R ^ 2| ≤ 8 * 4 :=
      mul_le_mul (by linarith) hmid (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (r - r'))
    linarith [show (d' + d) * (|2 * R * Real.cos a - (r + r') * R ^ 2| * |r - r'|) =
        (d' + d) * |2 * R * Real.cos a - (r + r') * R ^ 2| * |r - r'| by ring]
  have hdd_pos : 0 < d ^ 2 * d' ^ 2 := mul_pos (sq_pos_of_pos hd_pos) (sq_pos_of_pos hd'_pos)
  have hquot : |N| / d ^ 2 - |N'| / d' ^ 2 = ((|N| - |N'|) * d' ^ 2 + |N'| * (d' ^ 2 - d ^ 2)) / (d ^ 2 * d' ^ 2) := by
    rw [eq_div_iff hdd_pos.ne', sub_mul]
    have h1 : |N| / d ^ 2 * (d ^ 2 * d' ^ 2) = |N| * d' ^ 2 := by
      rw [← mul_assoc, div_mul_cancel₀ _ (sq_pos_of_pos hd_pos).ne']
    have h2 : |N'| / d' ^ 2 * (d ^ 2 * d' ^ 2) = |N'| * d ^ 2 := by
      rw [mul_comm (d ^ 2), ← mul_assoc, div_mul_cancel₀ _ (sq_pos_of_pos hd'_pos).ne']
    rw [h1, h2]; ring
  rw [hquot, abs_div, abs_of_pos hdd_pos]
  have hnum_b : |(|N| - |N'|) * d' ^ 2 + |N'| * (d' ^ 2 - d ^ 2)| ≤ 256 * |r - r'| + 80 * |φ - φ'| := by
    have habs_sub : abs (|N| - |N'|) ≤ |N - N'| := by
      rw [abs_le]
      have h1 : |N| ≤ |N - N'| + |N'| := by simpa [sub_add_cancel] using abs_add_le (N - N') N'
      have h2 : |N'| ≤ |N' - N| + |N| := by simpa [sub_add_cancel] using abs_add_le (N' - N) N
      rw [abs_sub_comm N' N] at h2
      constructor <;> linarith
    have h1 : |(|N| - |N'|) * d' ^ 2| ≤ (6 * |r - r'| + 5 * |φ - φ'|) * 16 := by
      rw [abs_mul, abs_of_pos (sq_pos_of_pos hd'_pos)]
      exact mul_le_mul (le_trans habs_sub hN_diff) (by nlinarith only [hd'_pos, hd'_le]) (sq_nonneg d') (by positivity)
    have h2 : abs (|N'| * (d' ^ 2 - d ^ 2)) ≤ 5 * (32 * |r - r'|) := by
      rw [abs_mul, abs_abs]
      exact mul_le_mul hN'_le hd2_diff (abs_nonneg _) (by norm_num)
    have htri := abs_add_le ((|N| - |N'|) * d' ^ 2) (|N'| * (d' ^ 2 - d ^ 2))
    linarith
  have hden_lb : (1 - R) ^ 8 ≤ d ^ 2 * d' ^ 2 := by
    have h1 : ((1 - R) ^ 2) ^ 2 ≤ d ^ 2 := by nlinarith only [hd_ge, sq_pos_of_pos h1R_pos]
    have h2 : ((1 - R) ^ 2) ^ 2 ≤ d' ^ 2 := by nlinarith only [hd'_ge, sq_pos_of_pos h1R_pos]
    have h3 : (((1 - R) ^ 2) ^ 2) * (((1 - R) ^ 2) ^ 2) ≤ d ^ 2 * d' ^ 2 :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have heq8 : (((1 - R) ^ 2) ^ 2) * (((1 - R) ^ 2) ^ 2) = (1 - R) ^ 8 := by ring
    linarith
  have h1R8 : 0 < (1 - R) ^ 8 := pow_pos h1R_pos 8
  calc |(|N| - |N'|) * d' ^ 2 + |N'| * (d' ^ 2 - d ^ 2)| / (d ^ 2 * d' ^ 2)
      ≤ (256 * |r - r'| + 80 * |φ - φ'|) / (d ^ 2 * d' ^ 2) :=
        div_le_div_of_nonneg_right hnum_b hdd_pos.le
    _ ≤ (256 * |r - r'| + 80 * |φ - φ'|) / (1 - R) ^ 8 :=
        div_le_div_of_nonneg_left (by positivity) h1R8 hden_lb
    _ = (256 / (1 - R) ^ 8) * |r - r'| + (80 / (1 - R) ^ 8) * |φ - φ'| := by ring

private lemma integral_const_eq (b c : ℝ) : ∫ _ in (0 : ℝ)..b, c = b * c := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) b, HasDerivAt (fun x => c * x) c t :=
    fun t _ => hasDerivAt_congr ((hasDerivAt_id t).const_mul c) (mul_one c)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const : Continuous fun _ : ℝ => c).intervalIntegrable 0 b)]
  ring

private lemma abs_integral_le_of_le {f : ℝ → ℝ} {b C : ℝ} (hb : 0 ≤ b)
    (hf : IntervalIntegrable f volume 0 b) (hbound : ∀ x ∈ Set.Icc (0 : ℝ) b, |f x| ≤ C) :
    |∫ x in (0 : ℝ)..b, f x| ≤ b * C := by
  have hcC : IntervalIntegrable (fun _ : ℝ => C) volume 0 b :=
    (continuous_const : Continuous fun _ : ℝ => C).intervalIntegrable 0 b
  have hcnC : IntervalIntegrable (fun _ : ℝ => -C) volume 0 b :=
    (continuous_const : Continuous fun _ : ℝ => -C).intervalIntegrable 0 b
  rw [abs_le]
  constructor
  · have h1 := intervalIntegral.integral_mono_on hb hcnC hf (fun x hx => (abs_le.mp (hbound x hx)).1)
    rw [integral_const_eq] at h1
    linarith
  · have h2 := intervalIntegral.integral_mono_on hb hf hcC (fun x hx => (abs_le.mp (hbound x hx)).2)
    rw [integral_const_eq] at h2
    exact h2

private lemma FInt_continuous_a {R s r φ : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Continuous (fun a => FInt R s r a φ) := by
  unfold FInt
  apply Continuous.div
  · apply continuous_abs.comp
    apply Continuous.add
    · apply Continuous.mul _ continuous_const
      apply Continuous.sub _ continuous_const
      exact continuous_const.mul (Real.continuous_cos.comp (continuous_id.add continuous_const))
    · exact (continuous_const.mul (Real.continuous_sin.comp (continuous_id.add continuous_const))).mul continuous_const
  · exact (continuous_const.sub (continuous_const.mul Real.continuous_cos)).pow 2
  · intro a
    have hge := FInt_den_ge (a := a) hR0 hR1 hr0 hr1
    have hpos : 0 < 1 + r ^ 2 * R ^ 2 - 2 * r * R * Real.cos a := lt_of_lt_of_le (sq_pos_of_pos (by linarith)) hge
    exact (sq_pos_of_pos hpos).ne'

private lemma abs_integral_sub_le {f g : ℝ → ℝ} {b C : ℝ} (hb : 0 ≤ b)
    (hf : Continuous f) (hg : Continuous g)
    (hbound : ∀ x ∈ Set.Icc (0 : ℝ) b, |f x - g x| ≤ C) :
    |(∫ x in (0 : ℝ)..b, f x) - (∫ x in (0 : ℝ)..b, g x)| ≤ b * C := by
  have hfi : IntervalIntegrable f volume 0 b := hf.continuousOn.intervalIntegrable_of_Icc hb
  have hgi : IntervalIntegrable g volume 0 b := hg.continuousOn.intervalIntegrable_of_Icc hb
  have hfgi : IntervalIntegrable (fun x => f x - g x) volume 0 b :=
    (hf.sub hg).continuousOn.intervalIntegrable_of_Icc hb
  rw [← intervalIntegral.integral_sub hfi hgi]
  exact abs_integral_le_of_le hb hfgi hbound

private lemma inner_a_lipschitz {R s r r' φ φ' : ℝ}
    (hR0 : 0 ≤ R) (hR1 : R < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr0' : 0 ≤ r') (hr1' : r' ≤ 1) :
    |(∫ a in (0 : ℝ)..(2 * π), FInt R s r a φ) - (∫ a in (0 : ℝ)..(2 * π), FInt R s r' a φ')| ≤
      (2 * π) * ((256 / (1 - R) ^ 8) * |r - r'| + (80 / (1 - R) ^ 8) * |φ - φ'|) :=
  abs_integral_sub_le (mul_nonneg (by norm_num) Real.pi_pos.le)
    (FInt_continuous_a (s := s) (φ := φ) hR0 hR1 hr0 hr1)
    (FInt_continuous_a (s := s) (φ := φ') hR0 hR1 hr0' hr1')
    (fun a _ => FInt_lipschitz (s := s) (a := a) (φ := φ) (φ' := φ') hR0 hR1 hr0 hr1 hr0' hr1')

private lemma inner_a_continuousOn {R s : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ a in (0 : ℝ)..(2 * π), FInt R s p.1 a p.2)
      (Set.Icc 0 1 ×ˢ Set.univ) := by
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  have h1R : 0 < 1 - R := by linarith
  have h1R8 : 0 < (1 - R) ^ 8 := pow_pos h1R 8
  set L := (2 * π) * (336 / (1 - R) ^ 8)
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨ε / (L + 1), by positivity, ?_⟩
  intro q hq hdist
  rw [Real.dist_eq]
  have hlip := inner_a_lipschitz (s := s) (φ := q.2) (φ' := p.2) hR0 hR1 hq.1.1 hq.1.2 hp.1.1 hp.1.2
  have hd1 : |q.1 - p.1| < ε / (L + 1) := by
    rw [← Real.dist_eq]
    exact lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_left _ _) hdist
  have hd2 : |q.2 - p.2| < ε / (L + 1) := by
    rw [← Real.dist_eq]
    exact lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_right _ _) hdist
  have hstep : (2 * π) * ((256 / (1 - R) ^ 8) * |q.1 - p.1| + (80 / (1 - R) ^ 8) * |q.2 - p.2|) ≤
      L * (ε / (L + 1)) := by
    have h1 := mul_le_mul_of_nonneg_left hd1.le (show 0 ≤ 256 / (1 - R) ^ 8 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hd2.le (show 0 ≤ 80 / (1 - R) ^ 8 by positivity)
    have hsum_eq : (256 / (1 - R) ^ 8) * (ε / (L + 1)) + (80 / (1 - R) ^ 8) * (ε / (L + 1)) =
        (336 / (1 - R) ^ 8) * (ε / (L + 1)) := by ring
    have h3 : (256 / (1 - R) ^ 8) * |q.1 - p.1| + (80 / (1 - R) ^ 8) * |q.2 - p.2| ≤
        (336 / (1 - R) ^ 8) * (ε / (L + 1)) := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * π)
    have h5 : (2 * π) * ((336 / (1 - R) ^ 8) * (ε / (L + 1))) = L * (ε / (L + 1)) := by dsimp only [L]; ring
    linarith
  have hlt : L * (ε / (L + 1)) < ε := by
    have hrew : L * (ε / (L + 1)) = (L * ε) / (L + 1) := by ring
    rw [hrew, div_lt_iff₀ (by linarith : 0 < L + 1)]
    nlinarith only [hε, hL_nn]
  linarith

private lemma inner_a_continuousOn_r {R s : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (φ : ℝ) :
    ContinuousOn (fun r => ∫ a in (0 : ℝ)..(2 * π), FInt R s r a φ) (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro r hr ε hε
  have h1R : 0 < 1 - R := by linarith
  have h1R8 : 0 < (1 - R) ^ 8 := pow_pos h1R 8
  set L := (2 * π) * (256 / (1 - R) ^ 8)
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨ε / (L + 1), by positivity, ?_⟩
  intro r' hr' hdist
  rw [Real.dist_eq] at hdist ⊢
  have hlip := inner_a_lipschitz (s := s) (φ := φ) (φ' := φ) hR0 hR1 hr'.1 hr'.2 hr.1 hr.2
  simp only [sub_self, abs_zero, mul_zero, add_zero] at hlip
  have hstep : (2 * π) * ((256 / (1 - R) ^ 8) * |r' - r|) ≤ L * (ε / (L + 1)) := by
    have h1 := mul_le_mul_of_nonneg_left hdist.le (show 0 ≤ (2 * π) * (256 / (1 - R) ^ 8) by positivity)
    have h2 : (2 * π) * ((256 / (1 - R) ^ 8) * |r' - r|) = (2 * π) * (256 / (1 - R) ^ 8) * |r' - r| := by ring
    dsimp only [L]; linarith
  have hlt : L * (ε / (L + 1)) < ε := by
    have hrew : L * (ε / (L + 1)) = (L * ε) / (L + 1) := by ring
    rw [hrew, div_lt_iff₀ (by linarith : 0 < L + 1)]
    nlinarith only [hε, hL_nn]
  linarith

private lemma IFn_continuous {R s : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    Continuous (IFn R s) := by
  rw [Metric.continuous_iff]
  intro φ ε hε
  have h1R : 0 < 1 - R := by linarith
  have h1R8 : 0 < (1 - R) ^ 8 := pow_pos h1R 8
  have h1R2 : 0 ≤ 1 - R ^ 2 := by nlinarith only [hR0, hR1]
  set L := (1 - R ^ 2) * ((2 * π) * (80 / (1 - R) ^ 8))
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨ε / (L + 1), by positivity, ?_⟩
  intro φ' hdist
  rw [Real.dist_eq] at hdist ⊢
  unfold IFn
  have hi_r1 : IntervalIntegrable (fun r => ∫ a in (0 : ℝ)..(2 * π), FInt R s r a φ') volume 0 1 :=
    (inner_a_continuousOn_r (s := s) hR0 hR1 φ').intervalIntegrable_of_Icc (by norm_num)
  have hi_r2 : IntervalIntegrable (fun r => ∫ a in (0 : ℝ)..(2 * π), FInt R s r a φ) volume 0 1 :=
    (inner_a_continuousOn_r (s := s) hR0 hR1 φ).intervalIntegrable_of_Icc (by norm_num)
  have hsub : (1 - R ^ 2) * (∫ r in (0 : ℝ)..1, ∫ a in (0 : ℝ)..(2 * π), FInt R s r a φ') -
      (1 - R ^ 2) * (∫ r in (0 : ℝ)..1, ∫ a in (0 : ℝ)..(2 * π), FInt R s r a φ) =
      (1 - R ^ 2) * ∫ r in (0 : ℝ)..1,
        ((∫ a in (0 : ℝ)..(2 * π), FInt R s r a φ') - (∫ a in (0 : ℝ)..(2 * π), FInt R s r a φ)) := by
    rw [← mul_sub, intervalIntegral.integral_sub hi_r1 hi_r2]
  rw [hsub, abs_mul, abs_of_nonneg h1R2]
  have hint_le : |∫ r in (0 : ℝ)..1,
        ((∫ a in (0 : ℝ)..(2 * π), FInt R s r a φ') - (∫ a in (0 : ℝ)..(2 * π), FInt R s r a φ))| ≤
      (2 * π) * (80 / (1 - R) ^ 8) * |φ' - φ| := by
    have hi_sub : IntervalIntegrable (fun r =>
        (∫ a in (0 : ℝ)..(2 * π), FInt R s r a φ') - (∫ a in (0 : ℝ)..(2 * π), FInt R s r a φ)) volume 0 1 :=
      ((inner_a_continuousOn_r (s := s) hR0 hR1 φ').sub
        (inner_a_continuousOn_r (s := s) hR0 hR1 φ)).intervalIntegrable_of_Icc (by norm_num)
    have h1 := abs_integral_le_of_le (C := (2 * π) * (80 / (1 - R) ^ 8) * |φ' - φ|)
      (by norm_num : (0 : ℝ) ≤ 1) hi_sub (fun r hr => by
        have hlip := inner_a_lipschitz (s := s) (φ := φ') (φ' := φ) hR0 hR1 hr.1 hr.2 hr.1 hr.2
        simp only [sub_self, abs_zero, mul_zero, zero_add] at hlip
        linarith [show (2 * π) * ((80 / (1 - R) ^ 8) * |φ' - φ|) = (2 * π) * (80 / (1 - R) ^ 8) * |φ' - φ| by ring])
    linarith
  have h1 := mul_le_mul_of_nonneg_left hint_le h1R2
  have h2 := mul_le_mul_of_nonneg_left hdist.le hL_nn
  have h3 : (1 - R ^ 2) * ((2 * π) * (80 / (1 - R) ^ 8) * |φ' - φ|) = L * |φ' - φ| := by dsimp only [L]; ring
  have hlt : L * (ε / (L + 1)) < ε := by
    have hrew : L * (ε / (L + 1)) = (L * ε) / (L + 1) := by ring
    rw [hrew, div_lt_iff₀ (by linarith : 0 < L + 1)]
    nlinarith only [hε, hL_nn]
  linarith

private lemma integral_integral_swap_of_continuousOn {f : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hcont : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc c d)) :
    ∫ x in a..b, ∫ y in c..d, f x y = ∫ y in c..d, ∫ x in a..b, f x y := by
  have hL : (∫ x in a..b, ∫ y in c..d, f x y) =
      ∫ x, (∫ y, f x y ∂(volume.restrict (Set.Ioc c d))) ∂(volume.restrict (Set.Ioc a b)) := by
    rw [intervalIntegral.integral_of_le hab]
    simp_rw [intervalIntegral.integral_of_le hcd]
  have hR : (∫ y in c..d, ∫ x in a..b, f x y) =
      ∫ y, (∫ x, f x y ∂(volume.restrict (Set.Ioc a b))) ∂(volume.restrict (Set.Ioc c d)) := by
    rw [intervalIntegral.integral_of_le hcd]
    simp_rw [intervalIntegral.integral_of_le hab]
  rw [hL, hR]
  apply MeasureTheory.integral_integral_swap
  rw [Measure.prod_restrict]
  exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

private lemma G_eq_quarter_integral_IFn {R s : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    OMA.S_mo_365805.G R s = (1 / 4) * ∫ φ in (0 : ℝ)..(2 * π), IFn R s φ := by
  unfold OMA.S_mo_365805.G IFn
  rw [intervalIntegral.integral_const_mul]
  have hpi : (0 : ℝ) ≤ 2 * π := by positivity
  have hstep1 : Set.EqOn
      (fun r => ∫ a in (0 : ℝ)..(2 * π), OMA.S_mo_365805.A R s r a)
      (fun r => (1 / 4) * ∫ φ in (0 : ℝ)..(2 * π), ∫ a in (0 : ℝ)..(2 * π), FInt R s r a φ)
      (Set.uIcc (0 : ℝ) 1) := by
    intro r hr
    rw [Set.uIcc_of_le (by norm_num)] at hr
    have hA_eq : ∀ a : ℝ, OMA.S_mo_365805.A R s r a =
        (1 / 4) * ∫ φ in (0 : ℝ)..(2 * π), FInt R s r a φ := by
      intro a
      unfold OMA.S_mo_365805.A FInt
      have hsq_sin : (1 - r ^ 2) ^ 2 * Real.sin (a + s) ^ 2 = ((1 - r ^ 2) * Real.sin (a + s)) ^ 2 := by ring
      rw [hsq_sin, sqrt_eq_integral_abs_cos_sin, mul_div_assoc]
      congr 1
      rw [div_eq_mul_inv, mul_comm, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro φ _
      dsimp only
      ring
    simp_rw [hA_eq]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    apply integral_integral_swap_of_continuousOn hpi hpi
    exact (FInt_continuousOn_a_phi (s := s) hR0 hR1 hr.1 hr.2).continuousOn
  rw [intervalIntegral.integral_congr hstep1, intervalIntegral.integral_const_mul]
  have hswap2 : ∫ r in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * π), ∫ a in (0 : ℝ)..(2 * π), FInt R s r a φ =
      ∫ φ in (0 : ℝ)..(2 * π), ∫ r in (0 : ℝ)..1, ∫ a in (0 : ℝ)..(2 * π), FInt R s r a φ := by
    apply integral_integral_swap_of_continuousOn (by norm_num) hpi
    exact (inner_a_continuousOn (s := s) hR0 hR1).mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ _))
  rw [hswap2]
  ring

private lemma IFn_add_pi (R s φ : ℝ) : IFn R s (φ + π) = IFn R s φ := by
  unfold IFn FInt
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  apply intervalIntegral.integral_congr
  intro a _
  dsimp only
  rw [Real.cos_add_pi, Real.sin_add_pi]
  have hneg : |((1 + r ^ 2) * Real.cos (a + s) - 2 * r * R * Real.cos s) * (-Real.cos φ) +
      (1 - r ^ 2) * Real.sin (a + s) * (-Real.sin φ)| =
      |((1 + r ^ 2) * Real.cos (a + s) - 2 * r * R * Real.cos s) * Real.cos φ +
      (1 - r ^ 2) * Real.sin (a + s) * Real.sin φ| := by
    rw [← abs_neg]
    congr 1; ring
  rw [hneg]

private lemma integral_IFn_fold {R s : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    ∫ φ in (0 : ℝ)..(2 * π), IFn R s φ =
      ∫ φ in (0 : ℝ)..(π / 2),
        (IFn R s φ + IFn R s (-φ) + IFn R s (π / 2 - φ) + IFn R s (φ + π / 2)) := by
  have hc : Continuous (IFn R s) := IFn_continuous hR0 hR1
  have hint : ∀ a b : ℝ, IntervalIntegrable (IFn R s) volume a b := fun a b => hc.intervalIntegrable a b
  have hsplit : ∫ φ in (0 : ℝ)..(2 * π), IFn R s φ =
      (∫ φ in (0 : ℝ)..(π / 2), IFn R s φ) +
      (∫ φ in (π / 2)..π, IFn R s φ) +
      (∫ φ in π..(3 * π / 2), IFn R s φ) +
      (∫ φ in (3 * π / 2)..(2 * π), IFn R s φ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (π / 2)) (hint (π / 2) (2 * π)),
        ← intervalIntegral.integral_add_adjacent_intervals (hint (π / 2) π) (hint π (2 * π)),
        ← intervalIntegral.integral_add_adjacent_intervals (hint π (3 * π / 2)) (hint (3 * π / 2) (2 * π))]
    ring
  have hJ2 : ∫ φ in (π / 2)..π, IFn R s φ = ∫ φ in (0 : ℝ)..(π / 2), IFn R s (φ + π / 2) := by
    rw [intervalIntegral.integral_comp_add_right (IFn R s) (π / 2)]
    congr 1 <;> ring
  have hJ3 : ∫ φ in π..(3 * π / 2), IFn R s φ = ∫ φ in (0 : ℝ)..(π / 2), IFn R s (π / 2 - φ) := by
    have h1 : ∫ φ in (0 : ℝ)..(π / 2), IFn R s (3 * π / 2 - φ) =
        ∫ φ in (3 * π / 2 - π / 2)..(3 * π / 2 - 0), IFn R s φ :=
      intervalIntegral.integral_comp_sub_left (IFn R s) (3 * π / 2)
    have h2 : ∫ φ in (0 : ℝ)..(π / 2), IFn R s (3 * π / 2 - φ) = ∫ φ in (0 : ℝ)..(π / 2), IFn R s (π / 2 - φ) := by
      apply intervalIntegral.integral_congr
      intro φ _
      dsimp only
      have heq : 3 * π / 2 - φ = (π / 2 - φ) + π := by ring
      rw [heq, IFn_add_pi]
    rw [← h2, h1]
    congr 1 <;> ring
  have hJ4 : ∫ φ in (3 * π / 2)..(2 * π), IFn R s φ = ∫ φ in (0 : ℝ)..(π / 2), IFn R s (-φ) := by
    have h1 : ∫ φ in (0 : ℝ)..(π / 2), IFn R s (2 * π - φ) =
        ∫ φ in (2 * π - π / 2)..(2 * π - 0), IFn R s φ :=
      intervalIntegral.integral_comp_sub_left (IFn R s) (2 * π)
    have h2 : ∫ φ in (0 : ℝ)..(π / 2), IFn R s (2 * π - φ) = ∫ φ in (0 : ℝ)..(π / 2), IFn R s (-φ) := by
      apply intervalIntegral.integral_congr
      intro φ _
      dsimp only
      have heq : 2 * π - φ = (-φ + π) + π := by ring
      rw [heq, IFn_add_pi, IFn_add_pi]
    rw [← h2, h1]
    congr 1 <;> ring
  rw [hsplit, hJ2, hJ3, hJ4]
  have hi1 : IntervalIntegrable (fun φ => IFn R s φ) volume 0 (π / 2) := hc.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun φ => IFn R s (-φ)) volume 0 (π / 2) := (hc.comp continuous_neg).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun φ => IFn R s (π / 2 - φ)) volume 0 (π / 2) :=
    (hc.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have hi4 : IntervalIntegrable (fun φ => IFn R s (φ + π / 2)) volume 0 (π / 2) :=
    (hc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
      intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2]
  ring

/-! ### Section 4: Radial kernel functions, exact IBP identities, and PAlt' <= gq -/

private lemma one_sub_sq_mul_sq_pos {r R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 < 1 - r ^ 2 * R ^ 2 := by
  have hr2 : r ^ 2 ≤ 1 := by nlinarith only [hr0, hr1]
  have hR2 : R ^ 2 < 1 := by nlinarith only [hR0, hR1]
  nlinarith only [hr2, hR2, sq_nonneg r, sq_nonneg R]

private lemma one_sub_pow_four_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ 1 - r ^ 4 := by
  have hr2 : r ^ 2 ≤ 1 := by nlinarith only [hr0, hr1]
  have h1 : 1 - r ^ 4 = (1 - r ^ 2) * (1 + r ^ 2) := by ring
  rw [h1]
  exact mul_nonneg (sub_nonneg.mpr hr2) (by positivity)

private noncomputable def D1 (q r : ℝ) : ℝ :=
  Real.sqrt ((1 - r ^ 2) ^ 2 + 4 * r ^ 2 * q)

private noncomputable def D2 (q r : ℝ) : ℝ :=
  Real.sqrt ((1 - r ^ 2) ^ 2 + 4 * r ^ 2 * (1 - q))

private noncomputable def SVal (q : ℝ) : ℝ :=
  Real.sqrt q + Real.sqrt (1 - q)

private noncomputable def gq (q r : ℝ) : ℝ :=
  ((1 - r ^ 4) / 2) * (1 / D1 q r + 1 / D2 q r)

private noncomputable def PAltDiv (q r : ℝ) : ℝ :=
  1 - (D1 q r + D2 q r - 2) / (2 * SVal q)

private noncomputable def PAlt (q r : ℝ) : ℝ :=
  r * PAltDiv q r

private noncomputable def RHSVal (R q : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, gq q r * ((1 - r ^ 2) / (1 - r ^ 2 * R ^ 2))

private lemma D1_arg_pos {q r : ℝ} (hq0 : 0 < q) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 < (1 - r ^ 2) ^ 2 + 4 * r ^ 2 * q := by
  by_cases hr : r = 1
  · subst hr; nlinarith
  · have hlt : r < 1 := lt_of_le_of_ne hr1 hr
    have h1 : 0 < 1 - r ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos h1, sq_nonneg r]

private lemma D2_arg_pos {q r : ℝ} (hq1 : q < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 < (1 - r ^ 2) ^ 2 + 4 * r ^ 2 * (1 - q) :=
  D1_arg_pos (by linarith) hr0 hr1

private lemma D1_pos {q r : ℝ} (hq0 : 0 < q) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 < D1 q r :=
  Real.sqrt_pos.mpr (D1_arg_pos hq0 hr0 hr1)

private lemma D2_pos {q r : ℝ} (hq1 : q < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 < D2 q r :=
  Real.sqrt_pos.mpr (D2_arg_pos hq1 hr0 hr1)

private lemma D1_sq {q r : ℝ} (hq0 : 0 ≤ q) : (D1 q r) ^ 2 = (1 - r ^ 2) ^ 2 + 4 * r ^ 2 * q :=
  Real.sq_sqrt (by positivity)

private lemma D2_sq {q r : ℝ} (hq1 : q ≤ 1) : (D2 q r) ^ 2 = (1 - r ^ 2) ^ 2 + 4 * r ^ 2 * (1 - q) :=
  Real.sq_sqrt (by have : 0 ≤ 1 - q := sub_nonneg.mpr hq1; positivity)

private lemma SVal_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    1 < SVal q ∧ SVal q ≤ Real.sqrt 2 ∧ SVal q ≤ 17 / 12 := by
  unfold SVal
  have hsq1 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
  have hsq2 : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have hpos1 : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hpos2 : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr (by linarith)
  have hS_sq : (Real.sqrt q + Real.sqrt (1 - q)) ^ 2 = 1 + 2 * Real.sqrt q * Real.sqrt (1 - q) := by
    nlinarith [hsq1, hsq2]
  have hgt1 : 1 < Real.sqrt q + Real.sqrt (1 - q) := by nlinarith [mul_pos hpos1 hpos2]
  have hle_sq2 : (Real.sqrt q + Real.sqrt (1 - q)) ^ 2 ≤ 2 := by
    have : 0 ≤ (Real.sqrt q - Real.sqrt (1 - q)) ^ 2 := sq_nonneg _
    nlinarith [hsq1, hsq2]
  have hle2 : Real.sqrt q + Real.sqrt (1 - q) ≤ Real.sqrt 2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hle17 : Real.sqrt q + Real.sqrt (1 - q) ≤ 17 / 12 := by nlinarith
  exact ⟨hgt1, hle2, hle17⟩

private lemma hasDerivAt_D1 {q r : ℝ} (hq0 : 0 < q) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    HasDerivAt (D1 q) (2 * r * (r ^ 2 - 1 + 2 * q) / D1 q r) r := by
  have harg_pos : 0 < (1 - r ^ 2) ^ 2 + 4 * r ^ 2 * q := D1_arg_pos hq0 hr0 hr1
  have h1 : HasDerivAt (fun t => (1 - t ^ 2) ^ 2 + 4 * t ^ 2 * q) (4 * r * (r ^ 2 - 1 + 2 * q)) r := by
    have ha : HasDerivAt (fun t => 1 - t ^ 2) (-2 * r) r :=
      hasDerivAt_congr ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)) (by ring)
    have hb : HasDerivAt (fun t => (1 - t ^ 2) ^ 2) (2 * (1 - r ^ 2) * (-2 * r)) r :=
      hasDerivAt_congr (ha.pow 2) (by ring)
    have hc : HasDerivAt (fun t => 4 * t ^ 2 * q) (8 * r * q) r :=
      hasDerivAt_congr (((hasDerivAt_pow 2 r).const_mul (4 : ℝ)).mul_const q) (by ring)
    exact hasDerivAt_congr (hb.add hc) (by ring)
  have hsq : HasDerivAt (D1 q)
      ((1 / (2 * Real.sqrt ((1 - r ^ 2) ^ 2 + 4 * r ^ 2 * q))) * (4 * r * (r ^ 2 - 1 + 2 * q))) r :=
    (Real.hasDerivAt_sqrt harg_pos.ne').comp r h1
  exact hasDerivAt_congr hsq (by
    unfold D1
    have hs : Real.sqrt ((1 - r ^ 2) ^ 2 + 4 * r ^ 2 * q) ≠ 0 := (Real.sqrt_pos.mpr harg_pos).ne'
    have h2s : 2 * Real.sqrt ((1 - r ^ 2) ^ 2 + 4 * r ^ 2 * q) ≠ 0 := mul_ne_zero two_ne_zero hs
    rw [eq_div_iff hs]
    have hrew : (1 / (2 * Real.sqrt ((1 - r ^ 2) ^ 2 + 4 * r ^ 2 * q))) * (4 * r * (r ^ 2 - 1 + 2 * q)) *
        Real.sqrt ((1 - r ^ 2) ^ 2 + 4 * r ^ 2 * q) =
        ((2 * Real.sqrt ((1 - r ^ 2) ^ 2 + 4 * r ^ 2 * q)) / (2 * Real.sqrt ((1 - r ^ 2) ^ 2 + 4 * r ^ 2 * q))) *
        (2 * r * (r ^ 2 - 1 + 2 * q)) := by ring
    rw [hrew, div_self h2s, one_mul])

private lemma hasDerivAt_D2 {q r : ℝ} (hq1 : q < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    HasDerivAt (D2 q) (2 * r * (r ^ 2 - 1 + 2 * (1 - q)) / D2 q r) r :=
  hasDerivAt_D1 (by linarith) hr0 hr1

private lemma D1_continuousOn {q : ℝ} (hq0 : 0 < q) : ContinuousOn (D1 q) (Set.Icc 0 1) := by
  intro r hr
  exact (hasDerivAt_D1 hq0 hr.1 hr.2).continuousAt.continuousWithinAt

private lemma D2_continuousOn {q : ℝ} (hq1 : q < 1) : ContinuousOn (D2 q) (Set.Icc 0 1) := by
  intro r hr
  exact (hasDerivAt_D2 hq1 hr.1 hr.2).continuousAt.continuousWithinAt

private lemma gq_continuousOn {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ContinuousOn (gq q) (Set.Icc 0 1) := by
  unfold gq
  apply ContinuousOn.mul
  · exact (by fun_prop : Continuous fun r : ℝ => (1 - r ^ 4) / 2).continuousOn
  · apply ContinuousOn.add
    · exact continuousOn_const.div (D1_continuousOn hq0) (fun r hr => (D1_pos hq0 hr.1 hr.2).ne')
    · exact continuousOn_const.div (D2_continuousOn hq1) (fun r hr => (D2_pos hq1 hr.1 hr.2).ne')

private lemma D1_add_D2_ge_two {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    2 ≤ D1 q r + D2 q r := by
  have hd1 := D1_sq (r := r) hq0
  have hd2 := D2_sq (r := r) hq1
  have hv_sq : (D1 q r * D2 q r) ^ 2 = (1 - r ^ 4) ^ 2 + 16 * r ^ 4 * q * (1 - q) := by
    have : (D1 q r * D2 q r) ^ 2 = (D1 q r) ^ 2 * (D2 q r) ^ 2 := by ring
    rw [this, hd1, hd2]; ring
  have h1r4 : 0 ≤ 1 - r ^ 4 := one_sub_pow_four_nonneg hr0 hr1
  have hv_ge : 1 - r ^ 4 ≤ D1 q r * D2 q r := by
    have hnn : 0 ≤ D1 q r * D2 q r := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h1 : (1 - r ^ 4) ^ 2 ≤ (D1 q r * D2 q r) ^ 2 := by
      rw [hv_sq]; have : 0 ≤ 16 * r ^ 4 * q * (1 - q) := by have := sub_nonneg.mpr hq1; positivity
      linarith
    nlinarith only [h1, h1r4, hnn]
  have hu_sq : (D1 q r + D2 q r) ^ 2 = 2 * (1 + r ^ 4) + 2 * (D1 q r * D2 q r) := by
    nlinarith only [hd1, hd2]
  have hu_nn : 0 ≤ D1 q r + D2 q r := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith only [hu_sq, hv_ge, hu_nn]

private lemma first_ibp_identity {R q : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    ∫ r in (0 : ℝ)..1, (D1 q r + D2 q r) * ((1 - R ^ 2) / (1 - r ^ 2 * R ^ 2) ^ 2 - 1) =
      -R ^ 2 * RHSVal R q := by
  let H : ℝ → ℝ := fun r => -R ^ 2 * r * (1 - r ^ 2) * (D1 q r + D2 q r) / (2 * (1 - r ^ 2 * R ^ 2))
  let F : ℝ → ℝ := fun r => (D1 q r + D2 q r) * ((1 - R ^ 2) / (1 - r ^ 2 * R ^ 2) ^ 2 - 1) +
    R ^ 2 * (gq q r * ((1 - r ^ 2) / (1 - r ^ 2 * R ^ 2)))
  have hω_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - r ^ 2 * R ^ 2 :=
    fun r hr => one_sub_sq_mul_sq_pos hR0 hR1 hr.1 hr.2
  have hH_deriv : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt H (F r) r := by
    intro r hr
    rw [Set.uIcc_of_le (by norm_num)] at hr
    have hω : 0 < 1 - r ^ 2 * R ^ 2 := hω_pos r hr
    have hD1_p : 0 < D1 q r := D1_pos hq0 hr.1 hr.2
    have hD2_p : 0 < D2 q r := D2_pos hq1 hr.1 hr.2
    have hD1_d := hasDerivAt_D1 hq0 hr.1 hr.2
    have hD2_d := hasDerivAt_D2 hq1 hr.1 hr.2
    have hf_d : HasDerivAt (fun t => D1 q t + D2 q t)
        (2 * r * (r ^ 2 - 1 + 2 * q) / D1 q r + 2 * r * (r ^ 2 - 1 + 2 * (1 - q)) / D2 q r) r :=
      hD1_d.add hD2_d
    have hpoly_d : HasDerivAt (fun t => -R ^ 2 * t * (1 - t ^ 2)) (-R ^ 2 * (1 - 3 * r ^ 2)) r := by
      have h1 : HasDerivAt (fun t => -R ^ 2 * t) (-R ^ 2) r :=
        hasDerivAt_congr ((hasDerivAt_id r).const_mul (-R ^ 2)) (by ring)
      have h2 : HasDerivAt (fun t => 1 - t ^ 2) (-2 * r) r :=
        hasDerivAt_congr ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)) (by ring)
      exact hasDerivAt_congr (h1.mul h2) (by ring)
    have hnum_d := hpoly_d.mul hf_d
    have hden_d : HasDerivAt (fun t => 2 * (1 - t ^ 2 * R ^ 2)) (-4 * r * R ^ 2) r := by
      have h1 : HasDerivAt (fun t => 1 - t ^ 2 * R ^ 2) (-2 * r * R ^ 2) r :=
        hasDerivAt_congr ((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_pow 2 r).mul_const (R ^ 2))) (by ring)
      exact hasDerivAt_congr (h1.const_mul (2 : ℝ)) (by ring)
    have hquot : HasDerivAt H
        (((-R ^ 2 * (1 - 3 * r ^ 2) * (D1 q r + D2 q r) +
          -R ^ 2 * r * (1 - r ^ 2) *
            (2 * r * (r ^ 2 - 1 + 2 * q) / D1 q r + 2 * r * (r ^ 2 - 1 + 2 * (1 - q)) / D2 q r)) *
          (2 * (1 - r ^ 2 * R ^ 2)) -
        -R ^ 2 * r * (1 - r ^ 2) * (D1 q r + D2 q r) * (-4 * r * R ^ 2)) /
        (2 * (1 - r ^ 2 * R ^ 2)) ^ 2) r :=
      hnum_d.div hden_d (by positivity : 2 * (1 - r ^ 2 * R ^ 2) ≠ 0)
    have hD1_id : r * (2 * r * (r ^ 2 - 1 + 2 * q) / D1 q r) = D1 q r - (1 - r ^ 4) / D1 q r := by
      have hsq := D1_sq (r := r) hq0.le
      field_simp [hD1_p.ne']
      nlinarith [hsq]
    have hD2_id : r * (2 * r * (r ^ 2 - 1 + 2 * (1 - q)) / D2 q r) = D2 q r - (1 - r ^ 4) / D2 q r := by
      have hsq := D2_sq (r := r) hq1.le
      field_simp [hD2_p.ne']
      nlinarith [hsq]
    have hrf : r * (2 * r * (r ^ 2 - 1 + 2 * q) / D1 q r + 2 * r * (r ^ 2 - 1 + 2 * (1 - q)) / D2 q r) =
        (D1 q r + D2 q r) - (1 - r ^ 4) * (1 / D1 q r + 1 / D2 q r) := by
      have : r * (2 * r * (r ^ 2 - 1 + 2 * q) / D1 q r + 2 * r * (r ^ 2 - 1 + 2 * (1 - q)) / D2 q r) =
          r * (2 * r * (r ^ 2 - 1 + 2 * q) / D1 q r) + r * (2 * r * (r ^ 2 - 1 + 2 * (1 - q)) / D2 q r) := by ring
      rw [this, hD1_id, hD2_id]; ring
    exact hasDerivAt_congr hquot (by
      dsimp only [F, gq]
      have hsub_rf : -R ^ 2 * r * (1 - r ^ 2) *
          (2 * r * (r ^ 2 - 1 + 2 * q) / D1 q r + 2 * r * (r ^ 2 - 1 + 2 * (1 - q)) / D2 q r) =
          -R ^ 2 * (1 - r ^ 2) * ((D1 q r + D2 q r) - (1 - r ^ 4) * (1 / D1 q r + 1 / D2 q r)) := by
        linear_combination (-R ^ 2 * (1 - r ^ 2)) * hrf
      rw [hsub_rf]
      set ω := 1 - r ^ 2 * R ^ 2
      have hω_ne : ω ≠ 0 := hω.ne'
      field_simp [hω_ne, hD1_p.ne', hD2_p.ne']
      dsimp only [ω]
      ring)
  have hcont1 : ContinuousOn (fun r => (D1 q r + D2 q r) * ((1 - R ^ 2) / (1 - r ^ 2 * R ^ 2) ^ 2 - 1)) (Set.Icc 0 1) := by
    apply ContinuousOn.mul ((D1_continuousOn hq0).add (D2_continuousOn hq1))
    apply ContinuousOn.sub _ continuousOn_const
    apply continuousOn_const.div
    · exact (by fun_prop : Continuous fun r : ℝ => (1 - r ^ 2 * R ^ 2) ^ 2).continuousOn
    · intro r hr; exact (sq_pos_of_pos (hω_pos r hr)).ne'
  have hcont2 : ContinuousOn (fun r => gq q r * ((1 - r ^ 2) / (1 - r ^ 2 * R ^ 2))) (Set.Icc 0 1) := by
    apply ContinuousOn.mul (gq_continuousOn hq0 hq1)
    apply ContinuousOn.div
    · exact (by fun_prop : Continuous fun r : ℝ => 1 - r ^ 2).continuousOn
    · exact (by fun_prop : Continuous fun r : ℝ => 1 - r ^ 2 * R ^ 2).continuousOn
    · intro r hr; exact (hω_pos r hr).ne'
  have hi1 : IntervalIntegrable (fun r => (D1 q r + D2 q r) * ((1 - R ^ 2) / (1 - r ^ 2 * R ^ 2) ^ 2 - 1)) volume 0 1 :=
    hcont1.intervalIntegrable_of_Icc (by norm_num)
  have hi2 : IntervalIntegrable (fun r => gq q r * ((1 - r ^ 2) / (1 - r ^ 2 * R ^ 2))) volume 0 1 :=
    hcont2.intervalIntegrable_of_Icc (by norm_num)
  have hF_int : IntervalIntegrable F volume 0 1 := hi1.add (hi2.const_mul (R ^ 2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hF_int
  have hH0 : H 0 = 0 := by simp [H]
  have hH1 : H 1 = 0 := by simp [H]
  rw [hH0, hH1, sub_zero] at hftc
  have hadd : ∫ r in (0 : ℝ)..1, F r =
      (∫ r in (0 : ℝ)..1, (D1 q r + D2 q r) * ((1 - R ^ 2) / (1 - r ^ 2 * R ^ 2) ^ 2 - 1)) +
      R ^ 2 * RHSVal R q := by
    unfold F RHSVal
    rw [intervalIntegral.integral_add hi1 (hi2.const_mul (R ^ 2)), intervalIntegral.integral_const_mul]
  linarith

private lemma PAlt_deriv_and_le_gq {q r : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    HasDerivAt (PAlt q) (1 + (1 - (D1 q r + D2 q r) + gq q r) / SVal q) r ∧
    1 + (1 - (D1 q r + D2 q r) + gq q r) / SVal q ≤ gq q r := by
  have hq1_lt : q < 1 := by linarith
  have hD1_p : 0 < D1 q r := D1_pos hq0 hr0 hr1
  have hD2_p : 0 < D2 q r := D2_pos hq1_lt hr0 hr1
  have ⟨hS_gt1, _, hS_le17⟩ := SVal_bounds hq0 hq1_lt
  have hS_pos : 0 < SVal q := by linarith
  constructor
  · have hD1_d := hasDerivAt_D1 hq0 hr0 hr1
    have hD2_d := hasDerivAt_D2 hq1_lt hr0 hr1
    have hD1_id : r * (2 * r * (r ^ 2 - 1 + 2 * q) / D1 q r) = D1 q r - (1 - r ^ 4) / D1 q r := by
      have hsq := D1_sq (r := r) hq0.le
      field_simp [hD1_p.ne']; nlinarith [hsq]
    have hD2_id : r * (2 * r * (r ^ 2 - 1 + 2 * (1 - q)) / D2 q r) = D2 q r - (1 - r ^ 4) / D2 q r := by
      have hsq := D2_sq (r := r) hq1_lt.le
      field_simp [hD2_p.ne']; nlinarith [hsq]
    have hdiv_d : HasDerivAt (PAltDiv q)
        (-((2 * r * (r ^ 2 - 1 + 2 * q) / D1 q r + 2 * r * (r ^ 2 - 1 + 2 * (1 - q)) / D2 q r) / (2 * SVal q))) r := by
      unfold PAltDiv
      have h1 : HasDerivAt (fun t => D1 q t + D2 q t - 2)
          (2 * r * (r ^ 2 - 1 + 2 * q) / D1 q r + 2 * r * (r ^ 2 - 1 + 2 * (1 - q)) / D2 q r) r :=
        (hD1_d.add hD2_d).sub_const 2
      exact hasDerivAt_congr ((hasDerivAt_const r (1 : ℝ)).sub (h1.div_const (2 * SVal q))) (by ring)
    have hP_d : HasDerivAt (PAlt q)
        (1 * PAltDiv q r + r * (-((2 * r * (r ^ 2 - 1 + 2 * q) / D1 q r +
          2 * r * (r ^ 2 - 1 + 2 * (1 - q)) / D2 q r) / (2 * SVal q)))) r :=
      (hasDerivAt_id r).mul hdiv_d
    exact hasDerivAt_congr hP_d (by
      unfold PAltDiv gq
      have hrf : r * (2 * r * (r ^ 2 - 1 + 2 * q) / D1 q r + 2 * r * (r ^ 2 - 1 + 2 * (1 - q)) / D2 q r) =
          (D1 q r + D2 q r) - (1 - r ^ 4) * (1 / D1 q r + 1 / D2 q r) := by
        have : r * (2 * r * (r ^ 2 - 1 + 2 * q) / D1 q r + 2 * r * (r ^ 2 - 1 + 2 * (1 - q)) / D2 q r) =
            r * (2 * r * (r ^ 2 - 1 + 2 * q) / D1 q r) + r * (2 * r * (r ^ 2 - 1 + 2 * (1 - q)) / D2 q r) := by ring
        rw [this, hD1_id, hD2_id]; ring
      have hsub_rf : r * -((2 * r * (r ^ 2 - 1 + 2 * q) / D1 q r + 2 * r * (r ^ 2 - 1 + 2 * (1 - q)) / D2 q r) /
          (2 * SVal q)) =
          -((D1 q r + D2 q r) - (1 - r ^ 4) * (1 / D1 q r + 1 / D2 q r)) / (2 * SVal q) := by
        rw [← hrf]; ring
      rw [hsub_rf]
      field_simp [hS_pos.ne', hD1_p.ne', hD2_p.ne']
      ring)
  · set u := D1 q r + D2 q r
    set v := D1 q r * D2 q r
    set x := r ^ 2
    set S := SVal q
    have hu_ge2 : 2 ≤ u := D1_add_D2_ge_two hq0.le hq1_lt.le hr0 hr1
    have hv_pos : 0 < v := mul_pos hD1_p hD2_p
    have hx0 : 0 ≤ x := sq_nonneg r
    have hx1 : x ≤ 1 := by dsimp only [x]; nlinarith only [hr0, hr1]
    have hS_gt1' : 1 < S := hS_gt1
    have hS_pos' : 0 < S := hS_pos
    have hS_le17' : S ≤ 17 / 12 := hS_le17
    have hd1 := D1_sq (r := r) hq0.le
    have hd2 := D2_sq (r := r) hq1_lt.le
    have h2v : 2 * v = u ^ 2 - 2 * (1 + x ^ 2) := by
      dsimp only [u, v, x]; nlinarith [hd1, hd2]
    have hgq_eq : gq q r = (1 - x ^ 2) * u / (2 * v) := by
      dsimp only [gq, u, v, x]
      field_simp [hD1_p.ne', hD2_p.ne']
      ring
    have hmain_quad : S * (u + 1 + x ^ 2) ≤ u ^ 2 + u - (1 + x ^ 2) := by
      by_cases hx_half : x ≤ 1 / 2
      · have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith only [hx0, hx_half]
        have hlin : 0 ≤ (u - 2) * (u + 3 - S) := by nlinarith only [hu_ge2, hS_le17']
        have hdecomp : u ^ 2 + u - (1 + x ^ 2) - S * (u + 1 + x ^ 2) =
            (u - 2) * (u + 3 - S) + (5 - 3 * S - (1 + S) * x ^ 2) := by ring
        have hconst : 0 ≤ 5 - 3 * S - (1 + S) * x ^ 2 := by
          have h1 : (1 + S) * x ^ 2 ≤ (1 + 17 / 12) * (1 / 4) := by nlinarith only [hS_pos', hS_le17', hx2, sq_nonneg x]
          linarith
        linarith
      · push Not at hx_half
        have hv_sq : v ^ 2 = (1 - x ^ 2) ^ 2 + 4 * x ^ 2 * (S ^ 2 - 1) ^ 2 := by
          have hS_sq : S ^ 2 - 1 = 2 * Real.sqrt q * Real.sqrt (1 - q) := by
            dsimp only [S, SVal]
            have h1 := Real.sq_sqrt hq0.le
            have h2 := Real.sq_sqrt (sub_nonneg.mpr hq1_lt.le)
            nlinarith only [h1, h2]
          have hS4 : (S ^ 2 - 1) ^ 2 = 4 * q * (1 - q) := by
            rw [hS_sq]
            have h1 := Real.sq_sqrt hq0.le
            have h2 := Real.sq_sqrt (sub_nonneg.mpr hq1_lt.le)
            rw [show (2 * Real.sqrt q * Real.sqrt (1 - q)) ^ 2 = 4 * Real.sqrt q ^ 2 * Real.sqrt (1 - q) ^ 2 by ring, h1, h2]
          rw [hS4]
          have : v ^ 2 = (D1 q r) ^ 2 * (D2 q r) ^ 2 := by dsimp only [v]; ring
          rw [this, hd1, hd2]
          dsimp only [x]; ring
        have hS2_ge1 : 0 ≤ S ^ 2 - 1 := by nlinarith only [hS_gt1']
        have hv_ge : 2 * x * (S ^ 2 - 1) ≤ v := by
          have hsq : (2 * x * (S ^ 2 - 1)) ^ 2 ≤ v ^ 2 := by
            rw [hv_sq]
            have : (2 * x * (S ^ 2 - 1)) ^ 2 = 4 * x ^ 2 * (S ^ 2 - 1) ^ 2 := by ring
            linarith [sq_nonneg (1 - x ^ 2)]
          have hnn : 0 ≤ 2 * x * (S ^ 2 - 1) := by positivity
          nlinarith only [hsq, hv_pos, hnn]
        have hu_ge_S : 2 * S * r ≤ u := by
          have hu_sq : u ^ 2 = 2 * (1 + x ^ 2) + 2 * v := by linarith [h2v]
          have h1 : (2 * S * r) ^ 2 ≤ u ^ 2 := by
            have hrx : (2 * S * r) ^ 2 = 4 * x * S ^ 2 := by dsimp only [x]; ring
            have hdiff : 2 * (1 + x ^ 2) + 2 * (2 * x * (S ^ 2 - 1)) - 4 * x * S ^ 2 = 2 * (1 - x) ^ 2 := by ring
            linarith [hu_sq, hv_ge, hrx, hdiff, sq_nonneg (1 - x)]
          have hnn : 0 ≤ 2 * S * r := by positivity
          nlinarith only [h1, hu_ge2, hnn]
        have hr_pos : 0 < r := by
          by_cases hr0' : r = 0
          · subst hr0'; dsimp only [x] at hx_half; norm_num at hx_half
          · exact lt_of_le_of_ne hr0 (Ne.symm hr0')
        have hr_ge : 1 < 2 * r := by
          have h4x : (2 * r) ^ 2 = 4 * x := by dsimp only [x]; ring
          have hlt : 1 < (2 * r) ^ 2 := by linarith
          nlinarith only [hlt, hr0]
        have hstep1 : 2 * r * (u ^ 2 + u - (1 + x ^ 2)) - u * (u + 1 + x ^ 2) ≥ 0 := by
          have hpoly_r : 0 ≤ r * (5 - x ^ 2) - (3 + x ^ 2) := by
            have hsq_diff : (r * (5 - x ^ 2)) ^ 2 - (3 + x ^ 2) ^ 2 =
                (1 - x) * (-x ^ 4 + 10 * x ^ 2 + 16 * x - 9) := by
              have hrx : r ^ 2 = x := rfl
              linear_combination ((5 - x ^ 2) ^ 2) * hrx
            have hfac : 0 ≤ -x ^ 4 + 10 * x ^ 2 + 16 * x - 9 := by
              have hx2_lb : 1 / 4 ≤ x ^ 2 := by nlinarith only [hx_half]
              have hx2_ub : x ^ 2 ≤ 1 := by nlinarith only [hx0, hx1]
              have hx4_ub : x ^ 4 ≤ 1 := by
                have : x ^ 4 = (x ^ 2) ^ 2 := by ring
                nlinarith only [this, hx2_ub, sq_nonneg x]
              linarith
            have hsq_ge : (3 + x ^ 2) ^ 2 ≤ (r * (5 - x ^ 2)) ^ 2 := by
              have : 0 ≤ (1 - x) * (-x ^ 4 + 10 * x ^ 2 + 16 * x - 9) := mul_nonneg (sub_nonneg.mpr hx1) hfac
              linarith [hsq_diff]
            have hnn1 : 0 ≤ r * (5 - x ^ 2) := by
              have : 0 ≤ 5 - x ^ 2 := by nlinarith only [hx0, hx1]
              positivity
            have hnn2 : 0 ≤ 3 + x ^ 2 := by positivity
            nlinarith only [hsq_ge, hnn1, hnn2]
          have hdecomp : 2 * r * (u ^ 2 + u - (1 + x ^ 2)) - u * (u + 1 + x ^ 2) =
              (2 * r - 1) * (u - 2) ^ 2 + (10 * r - 5 - x ^ 2) * (u - 2) +
              2 * (r * (5 - x ^ 2) - (3 + x ^ 2)) := by ring
          have hlin : 0 ≤ 10 * r - 5 - x ^ 2 := by
            have hr_lb : 7 / 10 ≤ r := by
              have : (7 / 10 : ℝ) ^ 2 ≤ r ^ 2 := by change (7 / 10 : ℝ) ^ 2 ≤ x; linarith
              nlinarith only [this, hr0]
            have hx2_ub : x ^ 2 ≤ 1 := by nlinarith only [hx0, hx1]
            linarith
          have h1 : 0 ≤ (2 * r - 1) * (u - 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
          have h2 : 0 ≤ (10 * r - 5 - x ^ 2) * (u - 2) := mul_nonneg hlin (by linarith)
          linarith [hdecomp, h1, h2, hpoly_r]
        have hS_mul : 2 * r * (S * (u + 1 + x ^ 2)) ≤ u * (u + 1 + x ^ 2) := by
          have hnn : 0 ≤ u + 1 + x ^ 2 := by positivity
          have h1 : 2 * r * S ≤ u := by linarith [hu_ge_S]
          have h2 := mul_le_mul_of_nonneg_right h1 hnn
          linarith
        have hdiff_mul : 0 ≤ 2 * r * (u ^ 2 + u - (1 + x ^ 2) - S * (u + 1 + x ^ 2)) := by linarith [hstep1, hS_mul]
        have hsub_nn := nonneg_of_mul_nonneg_right hdiff_mul (by linarith : 0 < 2 * r)
        linarith
    have hident : 2 * v * S * (gq q r - (1 + (1 - u + gq q r) / S)) =
        (u - 2) * (u ^ 2 + u - (1 + x ^ 2) - S * (u + 1 + x ^ 2)) := by
      rw [hgq_eq]
      field_simp [hv_pos.ne', hS_pos'.ne']
      rw [show v = (u ^ 2 - 2 * (1 + x ^ 2)) / 2 by linarith [h2v]]
      ring
    have hprod_nn : 0 ≤ 2 * v * S * (gq q r - (1 + (1 - u + gq q r) / S)) := by
      rw [hident]
      exact mul_nonneg (by linarith) (by linarith)
    have hden_pos : 0 < 2 * v * S := by positivity
    have hsub_nn := nonneg_of_mul_nonneg_right hprod_nn hden_pos
    linarith

private lemma second_ibp_ineq {R q : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) :
    (1 - R ^ 2) * ∫ r in (0 : ℝ)..1,
        (r ^ 2 * (1 - r ^ 2) / (1 - r ^ 2 * R ^ 2) ^ 3) *
          (4 * PAltDiv q r + (1 - r ^ 2 * R ^ 2) * gq q r) ≤ RHSVal R q := by
  have hq1_lt : q < 1 := by linarith
  have hω_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - r ^ 2 * R ^ 2 :=
    fun r hr => one_sub_sq_mul_sq_pos hR0 hR1 hr.1 hr.2
  have ⟨hS_gt1, _, _⟩ := SVal_bounds hq0 hq1_lt
  have hS_pos : 0 < SVal q := by linarith
  let K : ℝ → ℝ := fun r => PAlt q r * ((1 - r ^ 2) / (1 - r ^ 2 * R ^ 2)) ^ 2
  let P' : ℝ → ℝ := fun r => 1 + (1 - (D1 q r + D2 q r) + gq q r) / SVal q
  let K' : ℝ → ℝ := fun r =>
    P' r * ((1 - r ^ 2) / (1 - r ^ 2 * R ^ 2)) ^ 2 -
    4 * (1 - R ^ 2) * r ^ 2 * (1 - r ^ 2) * PAltDiv q r / (1 - r ^ 2 * R ^ 2) ^ 3
  have hK_deriv : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt K (K' r) r := by
    intro r hr
    rw [Set.uIcc_of_le (by norm_num)] at hr
    have hω : 0 < 1 - r ^ 2 * R ^ 2 := hω_pos r hr
    have hP := (PAlt_deriv_and_le_gq hq0 hq1 hr.1 hr.2).1
    have hq_d : HasDerivAt (fun t => (1 - t ^ 2) / (1 - t ^ 2 * R ^ 2))
        (-2 * r * (1 - R ^ 2) / (1 - r ^ 2 * R ^ 2) ^ 2) r := by
      have hn : HasDerivAt (fun t => 1 - t ^ 2) (-2 * r) r :=
        hasDerivAt_congr ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)) (by ring)
      have hd : HasDerivAt (fun t => 1 - t ^ 2 * R ^ 2) (-2 * r * R ^ 2) r :=
        hasDerivAt_congr ((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_pow 2 r).mul_const (R ^ 2))) (by ring)
      exact hasDerivAt_congr (hn.div hd hω.ne') (by field_simp [hω.ne']; ring)
    have hq2_d : HasDerivAt (fun t => ((1 - t ^ 2) / (1 - t ^ 2 * R ^ 2)) ^ 2)
        (-4 * r * (1 - R ^ 2) * (1 - r ^ 2) / (1 - r ^ 2 * R ^ 2) ^ 3) r :=
      hasDerivAt_congr (hq_d.pow 2) (by
        simp only [Nat.reduceSub, pow_one]
        set ω := 1 - r ^ 2 * R ^ 2
        have hω_ne : ω ≠ 0 := hω.ne'
        field_simp [hω_ne]
        ring)
    have hfull : HasDerivAt K _ r := hP.mul hq2_d
    exact hasDerivAt_congr hfull (by
      dsimp only [K', P', PAlt]
      set ω := 1 - r ^ 2 * R ^ 2
      have hω_ne : ω ≠ 0 := hω.ne'
      field_simp [hω_ne]
      ring)
  have hcont_P' : ContinuousOn P' (Set.Icc 0 1) := by
    dsimp only [P']
    exact continuousOn_const.add (((continuousOn_const.sub ((D1_continuousOn hq0).add (D2_continuousOn hq1_lt))).add
      (gq_continuousOn hq0 hq1_lt)).div_const _)
  have hcont_PAltDiv : ContinuousOn (PAltDiv q) (Set.Icc 0 1) := by
    unfold PAltDiv
    exact continuousOn_const.sub (((D1_continuousOn hq0).add (D2_continuousOn hq1_lt) |>.sub continuousOn_const).div_const _)
  have hcont_q2 : ContinuousOn (fun r => ((1 - r ^ 2) / (1 - r ^ 2 * R ^ 2)) ^ 2) (Set.Icc 0 1) := by
    apply ContinuousOn.pow
    exact (continuousOn_const.sub (continuousOn_pow 2)).div
      (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const))
      (fun r hr => (hω_pos r hr).ne')
  have hcont_term1 : ContinuousOn (fun r => P' r * ((1 - r ^ 2) / (1 - r ^ 2 * R ^ 2)) ^ 2) (Set.Icc 0 1) :=
    hcont_P'.mul hcont_q2
  have hcont_term2 : ContinuousOn
      (fun r => 4 * (1 - R ^ 2) * r ^ 2 * (1 - r ^ 2) * PAltDiv q r / (1 - r ^ 2 * R ^ 2) ^ 3) (Set.Icc 0 1) := by
    apply ContinuousOn.div
    · exact (((continuousOn_const.mul (continuousOn_pow 2)).mul (continuousOn_const.sub (continuousOn_pow 2))).mul hcont_PAltDiv)
    · exact (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).pow 3
    · intro r hr; exact (pow_pos (hω_pos r hr) 3).ne'
  have hi1 : IntervalIntegrable (fun r => P' r * ((1 - r ^ 2) / (1 - r ^ 2 * R ^ 2)) ^ 2) volume 0 1 :=
    hcont_term1.intervalIntegrable_of_Icc (by norm_num)
  have hi2 : IntervalIntegrable
      (fun r => 4 * (1 - R ^ 2) * r ^ 2 * (1 - r ^ 2) * PAltDiv q r / (1 - r ^ 2 * R ^ 2) ^ 3) volume 0 1 :=
    hcont_term2.intervalIntegrable_of_Icc (by norm_num)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hK_deriv (hi1.sub hi2)
  have hK0 : K 0 = 0 := by simp [K, PAlt]
  have hK1 : K 1 = 0 := by simp [K]
  rw [hK0, hK1, sub_zero] at hftc
  have heq_int : ∫ r in (0 : ℝ)..1,
        4 * (1 - R ^ 2) * r ^ 2 * (1 - r ^ 2) * PAltDiv q r / (1 - r ^ 2 * R ^ 2) ^ 3 =
      ∫ r in (0 : ℝ)..1, P' r * ((1 - r ^ 2) / (1 - r ^ 2 * R ^ 2)) ^ 2 := by
    have hsub := intervalIntegral.integral_sub hi1 hi2
    linarith
  have hi_gq2 : IntervalIntegrable (fun r => gq q r * ((1 - r ^ 2) / (1 - r ^ 2 * R ^ 2)) ^ 2) volume 0 1 :=
    ((gq_continuousOn hq0 hq1_lt).mul hcont_q2).intervalIntegrable_of_Icc (by norm_num)
  have hle_gq2 : ∫ r in (0 : ℝ)..1, P' r * ((1 - r ^ 2) / (1 - r ^ 2 * R ^ 2)) ^ 2 ≤
      ∫ r in (0 : ℝ)..1, gq q r * ((1 - r ^ 2) / (1 - r ^ 2 * R ^ 2)) ^ 2 := by
    apply intervalIntegral.integral_mono_on (by norm_num) hi1 hi_gq2
    intro r hr
    exact mul_le_mul_of_nonneg_right (PAlt_deriv_and_le_gq hq0 hq1 hr.1 hr.2).2 (sq_nonneg _)
  have hi_rem : IntervalIntegrable
      (fun r => (1 - R ^ 2) * (r ^ 2 * (1 - r ^ 2) / (1 - r ^ 2 * R ^ 2) ^ 3) *
        ((1 - r ^ 2 * R ^ 2) * gq q r)) volume 0 1 := by
    have hcont : ContinuousOn
        (fun r => (1 - R ^ 2) * (r ^ 2 * (1 - r ^ 2) / (1 - r ^ 2 * R ^ 2) ^ 3) *
          ((1 - r ^ 2 * R ^ 2) * gq q r)) (Set.Icc 0 1) := by
      apply ContinuousOn.mul
      · apply ContinuousOn.mul continuousOn_const
        apply ContinuousOn.div
        · exact (continuousOn_pow 2).mul (continuousOn_const.sub (continuousOn_pow 2))
        · exact (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).pow 3
        · intro r hr; exact (pow_pos (hω_pos r hr) 3).ne'
      · exact (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).mul (gq_continuousOn hq0 hq1_lt)
    exact hcont.intervalIntegrable_of_Icc (by norm_num)
  have hrhs_decomp : RHSVal R q =
      (∫ r in (0 : ℝ)..1, gq q r * ((1 - r ^ 2) / (1 - r ^ 2 * R ^ 2)) ^ 2) +
      (∫ r in (0 : ℝ)..1, (1 - R ^ 2) * (r ^ 2 * (1 - r ^ 2) / (1 - r ^ 2 * R ^ 2) ^ 3) *
        ((1 - r ^ 2 * R ^ 2) * gq q r)) := by
    rw [← intervalIntegral.integral_add hi_gq2 hi_rem]
    unfold RHSVal
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le (by norm_num)] at hr
    have hω := hω_pos r hr
    field_simp [hω.ne']
    ring
  have hlhs_decomp : (1 - R ^ 2) * ∫ r in (0 : ℝ)..1,
        (r ^ 2 * (1 - r ^ 2) / (1 - r ^ 2 * R ^ 2) ^ 3) *
          (4 * PAltDiv q r + (1 - r ^ 2 * R ^ 2) * gq q r) =
      (∫ r in (0 : ℝ)..1, 4 * (1 - R ^ 2) * r ^ 2 * (1 - r ^ 2) * PAltDiv q r / (1 - r ^ 2 * R ^ 2) ^ 3) +
      (∫ r in (0 : ℝ)..1, (1 - R ^ 2) * (r ^ 2 * (1 - r ^ 2) / (1 - r ^ 2 * R ^ 2) ^ 3) *
        ((1 - r ^ 2 * R ^ 2) * gq q r)) := by
    rw [← intervalIntegral.integral_add hi2 hi_rem, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    ring
  linarith

/-! ### Section 5: Polynomial Bernstein certificates -/

private lemma chk2_L1_nonneg (x u : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ (9 - x) * (1 + ((5/7 : ℝ) * u) - 5/8 * ((5/7 : ℝ) * u) ^ 2) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2) * (1 - x + 2 * x * ((5/7 : ℝ) * u) ^ 2) - 4 * ((1 - x + 2 * x * ((5/7 : ℝ) * u) ^ 2) + (1 + x - x * ((5/7 : ℝ) * u) ^ 2) - 2) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2) * (1 - x + 2 * x * ((5/7 : ℝ) * u) ^ 2) - 8 * (247/100 : ℝ) * ((5/7 : ℝ) * u) ^ 2 * (1 + ((5/7 : ℝ) * u) - 5/8 * ((5/7 : ℝ) * u) ^ 2) * (1 - x + 2 * x * ((5/7 : ℝ) * u) ^ 2) - (1 - x) * (4 * (247/100 : ℝ) * (1 - ((5/7 : ℝ) * u) ^ 2) - 1 - x) * (1 + ((5/7 : ℝ) * u) - 5/8 * ((5/7 : ℝ) * u) ^ 2) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2) := by
  have hxm : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hum : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  set r0 : ℝ := 22588608 + 16134720 * u - 7203000 * u ^ 2
  have hr0 : 0 ≤ r0 := by
    have : r0 = 22588608 * (1 - u) ^ 6 + 151666368 * u * (1 - u) ^ 5 + 412299720 * u ^ 2 * (1 - u) ^ 4 + 584307360 * u ^ 3 * (1 - u) ^ 3 + 456958320 * u ^ 4 * (1 - u) ^ 2 + 187393248 * u ^ 5 * (1 - u) + 31520328 * u ^ 6 := by dsimp [r0]; ring
    rw [this]; positivity
  set r1 : ℝ := 67765824 + 48404160 * u + 2267504400 * u ^ 2 + 1909481000 * u ^ 3 - 2002231875 * u ^ 4 - 821275000 * u ^ 5 + 366640625 * u ^ 6
  have hr1 : 0 ≤ r1 := by
    have : r1 = 67765824 * (1 - u) ^ 6 + 454999104 * u * (1 - u) ^ 5 + 3526012560 * u ^ 2 * (1 - u) ^ 4 + 12818856680 * u ^ 3 * (1 - u) ^ 3 + 18831766485 * u ^ 4 * (1 - u) ^ 2 + 10621337594 * u ^ 5 * (1 - u) + 1836289134 * u ^ 6 := by dsimp [r1]; ring
    rw [this]; positivity
  set r2 : ℝ := 45177216 + 32269440 * u + 5155907400 * u ^ 2 + 4241881000 * u ^ 3 - 4660971875 * u ^ 4 - 1749125000 * u ^ 5 + 780859375 * u ^ 6
  have hr2 : 0 ≤ r2 := by
    have : r2 = 45177216 * (1 - u) ^ 6 + 303332736 * u * (1 - u) ^ 5 + 5994912840 * u ^ 2 * (1 - u) ^ 4 + 26091749320 * u ^ 3 * (1 - u) ^ 3 + 40000468165 * u ^ 4 * (1 - u) ^ 2 + 22710614346 * u ^ 5 * (1 - u) + 3845997556 * u ^ 6 := by dsimp [r2]; ring
    rw [this]; positivity
  set r3 : ℝ := 3073280000 * u ^ 2 + 2195200000 * u ^ 3 - 3026240000 * u ^ 4 - 901600000 * u ^ 5 + 477500000 * u ^ 6
  have hr3 : 0 ≤ r3 := by
    have : r3 = 3073280000 * u ^ 2 * (1 - u) ^ 4 + 14488320000 * u ^ 3 * (1 - u) ^ 3 + 21999040000 * u ^ 4 * (1 - u) ^ 2 + 11924640000 * u ^ 5 * (1 - u) + 1818140000 * u ^ 6 := by dsimp [r3]; ring
    rw [this]; positivity
  have h_eq : (94119200 : ℝ) * ((9 - x) * (1 + ((5/7 : ℝ) * u) - 5/8 * ((5/7 : ℝ) * u) ^ 2) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2) * (1 - x + 2 * x * ((5/7 : ℝ) * u) ^ 2) - 4 * ((1 - x + 2 * x * ((5/7 : ℝ) * u) ^ 2) + (1 + x - x * ((5/7 : ℝ) * u) ^ 2) - 2) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2) * (1 - x + 2 * x * ((5/7 : ℝ) * u) ^ 2) - 8 * (247/100 : ℝ) * ((5/7 : ℝ) * u) ^ 2 * (1 + ((5/7 : ℝ) * u) - 5/8 * ((5/7 : ℝ) * u) ^ 2) * (1 - x + 2 * x * ((5/7 : ℝ) * u) ^ 2) - (1 - x) * (4 * (247/100 : ℝ) * (1 - ((5/7 : ℝ) * u) ^ 2) - 1 - x) * (1 + ((5/7 : ℝ) * u) - 5/8 * ((5/7 : ℝ) * u) ^ 2) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2)) =
      (1 - x) ^ 3 * r0 + x * (1 - x) ^ 2 * r1 + x ^ 2 * (1 - x) * r2 + x ^ 3 * r3 := by
    dsimp [r0, r1, r2, r3]; ring
  have h_nn : 0 ≤ (94119200 : ℝ) * ((9 - x) * (1 + ((5/7 : ℝ) * u) - 5/8 * ((5/7 : ℝ) * u) ^ 2) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2) * (1 - x + 2 * x * ((5/7 : ℝ) * u) ^ 2) - 4 * ((1 - x + 2 * x * ((5/7 : ℝ) * u) ^ 2) + (1 + x - x * ((5/7 : ℝ) * u) ^ 2) - 2) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2) * (1 - x + 2 * x * ((5/7 : ℝ) * u) ^ 2) - 8 * (247/100 : ℝ) * ((5/7 : ℝ) * u) ^ 2 * (1 + ((5/7 : ℝ) * u) - 5/8 * ((5/7 : ℝ) * u) ^ 2) * (1 - x + 2 * x * ((5/7 : ℝ) * u) ^ 2) - (1 - x) * (4 * (247/100 : ℝ) * (1 - ((5/7 : ℝ) * u) ^ 2) - 1 - x) * (1 + ((5/7 : ℝ) * u) - 5/8 * ((5/7 : ℝ) * u) ^ 2) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2)) := by rw [h_eq]; positivity
  linarith

private lemma chk2_U1_nonneg (x u : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ (9 - x) * (1 + ((5/7 : ℝ) * u) - 5/8 * ((5/7 : ℝ) * u) ^ 2) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2) * (1 - x + 2 * x * ((5/7 : ℝ) * u)) - 4 * ((1 - x + 2 * x * ((5/7 : ℝ) * u)) + (1 + x - x * ((5/7 : ℝ) * u) ^ 2) - 2) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2) * (1 - x + 2 * x * ((5/7 : ℝ) * u)) - 8 * (247/100 : ℝ) * ((5/7 : ℝ) * u) ^ 2 * (1 + ((5/7 : ℝ) * u) - 5/8 * ((5/7 : ℝ) * u) ^ 2) * (1 - x + 2 * x * ((5/7 : ℝ) * u)) - (1 - x) * (4 * (247/100 : ℝ) * (1 - ((5/7 : ℝ) * u) ^ 2) - 1 - x) * (1 + ((5/7 : ℝ) * u) - 5/8 * ((5/7 : ℝ) * u) ^ 2) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2) := by
  have hxm : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hum : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  set r0 : ℝ := 22588608 + 16134720 * u - 7203000 * u ^ 2
  have hr0 : 0 ≤ r0 := by
    have : r0 = 22588608 * (1 - u) ^ 6 + 151666368 * u * (1 - u) ^ 5 + 412299720 * u ^ 2 * (1 - u) ^ 4 + 584307360 * u ^ 3 * (1 - u) ^ 3 + 456958320 * u ^ 4 * (1 - u) ^ 2 + 187393248 * u ^ 5 * (1 - u) + 31520328 * u ^ 6 := by dsimp [r0]; ring
    rw [this]; positivity
  set r1 : ℝ := 67765824 + 1392964160 * u + 3035824400 * u ^ 2 - 1452605000 * u ^ 3 - 1450981875 * u ^ 4 + 302575000 * u ^ 5 + 57890625 * u ^ 6
  have hr1 : 0 ≤ r1 := by
    have : r1 = 67765824 * (1 - u) ^ 6 + 1799559104 * u * (1 - u) ^ 5 + 11017132560 * u ^ 2 * (1 - u) ^ 4 + 25975650680 * u ^ 3 * (1 - u) ^ 3 + 27352278485 * u ^ 4 * (1 - u) ^ 2 + 12557509594 * u ^ 5 * (1 - u) + 1953433134 * u ^ 6 := by dsimp [r1]; ring
    rw [this]; positivity
  set r2 : ℝ := 45177216 + 4872685440 * u + 5155907400 * u ^ 2 - 3974341000 * u ^ 3 - 2823471875 * u ^ 4 + 882481250 * u ^ 5 + 57890625 * u ^ 6
  have hr2 : 0 ≤ r2 := by
    have : r2 = 45177216 * (1 - u) ^ 6 + 5143748736 * u * (1 - u) ^ 5 + 30196992840 * u ^ 2 * (1 - u) ^ 4 + 66279687320 * u ^ 3 * (1 - u) ^ 3 + 65593462165 * u ^ 4 * (1 - u) ^ 2 + 28570634596 * u ^ 5 * (1 - u) + 4216329056 * u ^ 6 := by dsimp [r2]; ring
    rw [this]; positivity
  set r3 : ℝ := 4302592000 * u - 2041536000 * u ^ 3 - 968240000 * u ^ 4 + 458500000 * u ^ 5
  have hr3 : 0 ≤ r3 := by
    have : r3 = 4302592000 * u * (1 - u) ^ 5 + 21512960000 * u ^ 2 * (1 - u) ^ 4 + 40984384000 * u ^ 3 * (1 - u) ^ 3 + 35933072000 * u ^ 4 * (1 - u) ^ 2 + 13910372000 * u ^ 5 * (1 - u) + 1751316000 * u ^ 6 := by dsimp [r3]; ring
    rw [this]; positivity
  have h_eq : (94119200 : ℝ) * ((9 - x) * (1 + ((5/7 : ℝ) * u) - 5/8 * ((5/7 : ℝ) * u) ^ 2) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2) * (1 - x + 2 * x * ((5/7 : ℝ) * u)) - 4 * ((1 - x + 2 * x * ((5/7 : ℝ) * u)) + (1 + x - x * ((5/7 : ℝ) * u) ^ 2) - 2) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2) * (1 - x + 2 * x * ((5/7 : ℝ) * u)) - 8 * (247/100 : ℝ) * ((5/7 : ℝ) * u) ^ 2 * (1 + ((5/7 : ℝ) * u) - 5/8 * ((5/7 : ℝ) * u) ^ 2) * (1 - x + 2 * x * ((5/7 : ℝ) * u)) - (1 - x) * (4 * (247/100 : ℝ) * (1 - ((5/7 : ℝ) * u) ^ 2) - 1 - x) * (1 + ((5/7 : ℝ) * u) - 5/8 * ((5/7 : ℝ) * u) ^ 2) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2)) =
      (1 - x) ^ 3 * r0 + x * (1 - x) ^ 2 * r1 + x ^ 2 * (1 - x) * r2 + x ^ 3 * r3 := by
    dsimp [r0, r1, r2, r3]; ring
  have h_nn : 0 ≤ (94119200 : ℝ) * ((9 - x) * (1 + ((5/7 : ℝ) * u) - 5/8 * ((5/7 : ℝ) * u) ^ 2) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2) * (1 - x + 2 * x * ((5/7 : ℝ) * u)) - 4 * ((1 - x + 2 * x * ((5/7 : ℝ) * u)) + (1 + x - x * ((5/7 : ℝ) * u) ^ 2) - 2) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2) * (1 - x + 2 * x * ((5/7 : ℝ) * u)) - 8 * (247/100 : ℝ) * ((5/7 : ℝ) * u) ^ 2 * (1 + ((5/7 : ℝ) * u) - 5/8 * ((5/7 : ℝ) * u) ^ 2) * (1 - x + 2 * x * ((5/7 : ℝ) * u)) - (1 - x) * (4 * (247/100 : ℝ) * (1 - ((5/7 : ℝ) * u) ^ 2) - 1 - x) * (1 + ((5/7 : ℝ) * u) - 5/8 * ((5/7 : ℝ) * u) ^ 2) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2)) := by rw [h_eq]; positivity
  linarith

private lemma chk1_M_nonneg (x u : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ (((5 - 6 * x + x ^ 2) * (1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2) + 4 * x) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2) - 4 * (247/100 : ℝ) * ((5/7 : ℝ) * u) ^ 2 * (1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2)) := by
  have hxm : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hum : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  set r0 : ℝ := 192080 + 137200 * u - 145824 * u ^ 2 - 69160 * u ^ 3 + 24700 * u ^ 4
  have hr0 : 0 ≤ r0 := by
    have : r0 = 192080 * (1 - u) ^ 4 + 905520 * u * (1 - u) ^ 3 + 1418256 * u ^ 2 * (1 - u) ^ 2 + 819112 * u ^ 3 * (1 - u) + 138996 * u ^ 4 := by dsimp [r0]; ring
    rw [this]; positivity
  set r1 : ℝ := 691488 + 384160 * u - 464422 * u ^ 2 - 233730 * u ^ 3 + 83475 * u ^ 4
  have hr1 : 0 ≤ r1 := by
    have : r1 = 691488 * (1 - u) ^ 4 + 3150112 * u * (1 - u) ^ 3 + 4836986 * u ^ 2 * (1 - u) ^ 2 + 2755858 * u ^ 3 * (1 - u) + 460971 * u ^ 4 := by dsimp [r1]; ring
    rw [this]; positivity
  set r2 : ℝ := 768320 + 219520 * u - 427672 * u ^ 2 - 228480 * u ^ 3 + 81600 * u ^ 4
  have hr2 : 0 ≤ r2 := by
    have : r2 = 768320 * (1 - u) ^ 4 + 3292800 * u * (1 - u) ^ 3 + 4840808 * u ^ 2 * (1 - u) ^ 2 + 2648016 * u ^ 3 * (1 - u) + 413288 * u ^ 4 := by dsimp [r2]; ring
    rw [this]; positivity
  set r3 : ℝ := 307328 - 126224 * u ^ 2 - 69160 * u ^ 3 + 24700 * u ^ 4
  have hr3 : 0 ≤ r3 := by
    have : r3 = 307328 * (1 - u) ^ 4 + 1229312 * u * (1 - u) ^ 3 + 1717744 * u ^ 2 * (1 - u) ^ 2 + 907704 * u ^ 3 * (1 - u) + 136644 * u ^ 4 := by dsimp [r3]; ring
    rw [this]; positivity
  have h_eq : (19208 : ℝ) * ((((5 - 6 * x + x ^ 2) * (1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2) + 4 * x) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2) - 4 * (247/100 : ℝ) * ((5/7 : ℝ) * u) ^ 2 * (1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2))) =
      (1 - x) ^ 3 * r0 + x * (1 - x) ^ 2 * r1 + x ^ 2 * (1 - x) * r2 + x ^ 3 * r3 := by
    dsimp [r0, r1, r2, r3]; ring
  have h_nn : 0 ≤ (19208 : ℝ) * ((((5 - 6 * x + x ^ 2) * (1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2) + 4 * x) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2) - 4 * (247/100 : ℝ) * ((5/7 : ℝ) * u) ^ 2 * (1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2))) := by rw [h_eq]; positivity
  linarith

private lemma chk1_Q_nonneg (x u : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ x * (((5 - 6 * x + x ^ 2) * (1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2) + 4 * x) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2) - 4 * (247/100 : ℝ) * ((5/7 : ℝ) * u) ^ 2 * (1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2)) ^ 2 + 2 * (1 - x + 2 * x * ((5/7 : ℝ) * u) ^ 2 + 3/2 * x ^ 2 * ((5/7 : ℝ) * u) ^ 2 * (1 - ((5/7 : ℝ) * u) ^ 2)) * (((5 - 6 * x + x ^ 2) * (1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2) + 4 * x) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2) - 4 * (247/100 : ℝ) * ((5/7 : ℝ) * u) ^ 2 * (1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2)) * ((1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2)) - 4 * (247/100 : ℝ) * (1 - ((5/7 : ℝ) * u) ^ 2) * ((1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2)) ^ 2 := by
  have hxm : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hum : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  set r0 : ℝ := 10630108570368 + 15185869386240 * u - 3873946272000 * u ^ 3 + 691776120000 * u ^ 4
  have hr0 : 0 ≤ r0 := by
    have : r0 = 10630108570368 * (1 - u) ^ 12 + 142747172230656 * u * (1 - u) ^ 11 + 868631728892928 * u ^ 2 * (1 - u) ^ 10 + 3169972755452160 * u ^ 3 * (1 - u) ^ 9 + 7733398450733760 * u ^ 4 * (1 - u) ^ 8 + 13296455028358656 * u ^ 5 * (1 - u) ^ 7 + 16532050219974912 * u ^ 6 * (1 - u) ^ 6 + 14985539876622336 * u ^ 7 * (1 - u) ^ 5 + 9833547737919360 * u ^ 8 * (1 - u) ^ 4 + 4557620310082560 * u ^ 9 * (1 - u) ^ 3 + 1416717647455488 * u ^ 10 * (1 - u) ^ 2 + 265274558605056 * u ^ 11 * (1 - u) + 22633807804608 * u ^ 12 := by dsimp [r0]; ring
    rw [this]; positivity
  set r1 : ℝ := 1070097596083712 + 1022515205340160 * u - 620541627003200 * u ^ 2 - 759939127024000 * u ^ 3 + 45163756954400 * u ^ 4 + 191180566192000 * u ^ 5 - 28618119250000 * u ^ 6 - 7887525100000 * u ^ 7 + 1408486625000 * u ^ 8
  have hr1 : 0 ≤ r1 := by
    have : r1 = 1070097596083712 * (1 - u) ^ 12 + 13863686358344704 * u * (1 - u) ^ 11 + 81253566973263552 * u ^ 2 * (1 - u) ^ 10 + 284694452035069440 * u ^ 3 * (1 - u) ^ 9 + 663694657341158240 * u ^ 4 * (1 - u) ^ 8 + 1083677000669131904 * u ^ 5 * (1 - u) ^ 7 + 1269597806346633008 * u ^ 6 * (1 - u) ^ 6 + 1074154866994501824 * u ^ 7 * (1 - u) ^ 5 + 650447738023897240 * u ^ 8 * (1 - u) ^ 4 + 274411484625809440 * u ^ 9 * (1 - u) ^ 3 + 76362276811980992 * u ^ 10 * (1 - u) ^ 2 + 12538031622977504 * u ^ 11 * (1 - u) + 913379212818072 * u ^ 12 := by dsimp [r1]; ring
    rw [this]; positivity
  set r2 : ℝ := 6916657309786112 + 3806591259484160 * u - 3507212691584000 * u ^ 2 - 379646734656000 * u ^ 3 - 950996738246100 * u ^ 4 - 1695889981723000 * u ^ 5 + 277644286937500 * u ^ 6 + 829931970962500 * u ^ 7 - 77314488453125 * u ^ 8 - 101268070312500 * u ^ 9 + 18083583984375 * u ^ 10
  have hr2 : 0 ≤ r2 := by
    have : r2 = 6916657309786112 * (1 - u) ^ 12 + 86806478976917504 * u * (1 - u) ^ 11 + 494864673608625152 * u ^ 2 * (1 - u) ^ 10 + 1695575353774077440 * u ^ 3 * (1 - u) ^ 9 + 3889640537687581740 * u ^ 4 * (1 - u) ^ 8 + 6290331035654985704 * u ^ 5 * (1 - u) ^ 7 + 7343010030924291108 * u ^ 6 * (1 - u) ^ 6 + 6218610955121081524 * u ^ 7 * (1 - u) ^ 5 + 3777881418807492115 * u ^ 8 * (1 - u) ^ 4 + 1597826029988810440 * u ^ 9 * (1 - u) ^ 3 + 443842826317558017 * u ^ 10 * (1 - u) ^ 2 + 72142870845641554 * u ^ 11 * (1 - u) + 5136579706179922 * u ^ 12 := by dsimp [r2]; ring
    rw [this]; positivity
  set r3 : ℝ := 18460955217205760 + 50619564620800 * u - 6775790292812800 * u ^ 2 + 14491141688128000 * u ^ 3 - 6870714659039000 * u ^ 4 - 14500689845670000 * u ^ 5 + 2474915835437500 * u ^ 6 + 5324781134750000 * u ^ 7 - 526411371718750 * u ^ 8 - 701657414062500 * u ^ 9 + 116786044921875 * u ^ 10 + 12157031250000 * u ^ 11 - 2170898437500 * u ^ 12
  have hr3 : 0 ≤ r3 := by
    have : r3 = 18460955217205760 * (1 - u) ^ 12 + 221582082171089920 * u * (1 - u) ^ 11 + 1212204069253596160 * u ^ 2 * (1 - u) ^ 10 + 4010927462599411200 * u ^ 3 * (1 - u) ^ 9 + 8965164058036820200 * u ^ 4 * (1 - u) ^ 8 + 14276900846868915920 * u ^ 5 * (1 - u) ^ 7 + 16584238876327651340 * u ^ 6 * (1 - u) ^ 6 + 14093747238279194920 * u ^ 7 * (1 - u) ^ 5 + 8632592241157568950 * u ^ 8 * (1 - u) ^ 4 + 3681578102263593700 * u ^ 9 * (1 - u) ^ 3 + 1026308055225078535 * u ^ 10 * (1 - u) ^ 2 + 165788615968726170 * u ^ 11 * (1 - u) + 11553922034573385 * u ^ 12 := by dsimp [r3]; ring
    rw [this]; positivity
  set r4 : ℝ := 26238651321191680 - 17691537834969600 * u - 3283944254774400 * u ^ 2 + 44671765777856000 * u ^ 3 - 17705214248862000 * u ^ 4 - 36119130073460000 * u ^ 5 + 6755442345312500 * u ^ 6 + 12604508391125000 * u ^ 7 - 1302006776875000 * u ^ 8 - 1796963601562500 * u ^ 9 + 283616689453125 * u ^ 10 + 53242382812500 * u ^ 11 - 9507568359375 * u ^ 12
  have hr4 : 0 ≤ r4 := by
    have : r4 = 26238651321191680 * (1 - u) ^ 12 + 297172278019330560 * u * (1 - u) ^ 11 + 1533860126759210880 * u ^ 2 * (1 - u) ^ 10 + 4811301032968953600 * u ^ 3 * (1 - u) ^ 9 + 10305591847506891600 * u ^ 4 * (1 - u) ^ 8 + 15979153774209374560 * u ^ 5 * (1 - u) ^ 7 + 18391998905725393620 * u ^ 6 * (1 - u) ^ 6 + 15711753335418630560 * u ^ 7 * (1 - u) ^ 5 + 9748456733324143100 * u ^ 8 * (1 - u) ^ 4 + 4210241952260227100 * u ^ 9 * (1 - u) ^ 3 + 1179332156616948005 * u ^ 10 * (1 - u) ^ 2 + 188564478494509810 * u ^ 11 * (1 - u) + 12698922548887930 * u ^ 12 := by dsimp [r4]; ring
    rw [this]; positivity
  set r5 : ℝ := 21731485287355648 - 29698498563023360 * u + 5671651039521600 * u ^ 2 + 53201549811088000 * u ^ 3 - 22405815689859000 * u ^ 4 - 40238961578970000 * u ^ 5 + 8661885565812500 * u ^ 6 + 13927948294750000 * u ^ 7 - 1529162760781250 * u ^ 8 - 2122481320312500 * u ^ 9 + 323433017578125 * u ^ 10 + 81247851562500 * u ^ 11 - 14508544921875 * u ^ 12
  have hr5 : 0 ≤ r5 := by
    have : r5 = 21731485287355648 * (1 - u) ^ 12 + 231079324885244416 * u * (1 - u) ^ 11 + 1113266195811737408 * u ^ 2 * (1 - u) ^ 10 + 3257427402458261760 * u ^ 3 * (1 - u) ^ 9 + 6568465383730596360 * u ^ 4 * (1 - u) ^ 8 + 9787200252631882416 * u ^ 5 * (1 - u) ^ 7 + 11118789287027724932 * u ^ 6 * (1 - u) ^ 6 + 9589436739524563096 * u ^ 7 * (1 - u) ^ 5 + 6072290794586037210 * u ^ 8 * (1 - u) ^ 4 + 2671391537197630660 * u ^ 9 * (1 - u) ^ 3 + 752948444429046593 * u ^ 10 * (1 - u) ^ 2 + 118560615129638066 * u ^ 11 * (1 - u) + 7589772409800388 * u ^ 12 := by dsimp [r5]; ring
    rw [this]; positivity
  set r6 : ℝ := 10176557271365632 - 19883364983050240 * u + 7961282417816000 * u ^ 2 + 28573582044560000 * u ^ 3 - 14280225490421100 * u ^ 4 - 20892059654473000 * u ^ 5 + 5455082654437500 * u ^ 6 + 7247716434087500 * u ^ 7 - 875870206421875 * u ^ 8 - 1169434382812500 * u ^ 9 + 174787880859375 * u ^ 10 + 52319531250000 * u ^ 11 - 9342773437500 * u ^ 12
  have hr6 : 0 ≤ r6 := by
    have : r6 = 10176557271365632 * (1 - u) ^ 12 + 102235322273337344 * u * (1 - u) ^ 11 + 460897047514395072 * u ^ 2 * (1 - u) ^ 10 + 1253443931855395840 * u ^ 3 * (1 - u) ^ 9 + 2357780348835037140 * u ^ 4 * (1 - u) ^ 8 + 3347191894679239544 * u ^ 5 * (1 - u) ^ 7 + 3748438847398368788 * u ^ 6 * (1 - u) ^ 6 + 3281785575809759564 * u ^ 7 * (1 - u) ^ 5 + 2134377129819874765 * u ^ 8 * (1 - u) ^ 4 + 959613346229097840 * u ^ 9 * (1 - u) ^ 3 + 272109469423852837 * u ^ 10 * (1 - u) ^ 2 + 42049702933261394 * u ^ 11 * (1 - u) + 2531030743759792 * u ^ 12 := by dsimp [r6]; ring
    rw [this]; positivity
  set r7 : ℝ := 2168542148355072 - 5001212984535040 * u + 2860909321872000 * u ^ 2 + 5848367555296000 * u ^ 3 - 3695370607903100 * u ^ 4 - 4141623276833000 * u ^ 5 + 1377780085937500 * u ^ 6 + 1436133149587500 * u ^ 7 - 200814800484375 * u ^ 8 - 243527320312500 * u ^ 9 + 36269091796875 * u ^ 10 + 12157031250000 * u ^ 11 - 2170898437500 * u ^ 12
  have hr7 : 0 ≤ r7 := by
    have : r7 = 2168542148355072 * (1 - u) ^ 12 + 21021292795725824 * u * (1 - u) ^ 11 + 90971348283421312 * u ^ 2 * (1 - u) ^ 10 + 236470019262704640 * u ^ 3 * (1 - u) ^ 9 + 425909077861479940 * u ^ 4 * (1 - u) ^ 8 + 587230859075892024 * u ^ 5 * (1 - u) ^ 7 + 654142418589701748 * u ^ 6 * (1 - u) ^ 6 + 580556414530214444 * u ^ 7 * (1 - u) ^ 5 + 384727143093757065 * u ^ 8 * (1 - u) ^ 4 + 175423701419984640 * u ^ 9 * (1 - u) ^ 3 + 50023584395014377 * u ^ 10 * (1 - u) ^ 2 + 7697436681234874 * u ^ 11 * (1 - u) + 455438495589432 * u ^ 12 := by dsimp [r7]; ring
    rw [this]; positivity
  have h_eq : (22146059521600 : ℝ) * (x * (((5 - 6 * x + x ^ 2) * (1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2) + 4 * x) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2) - 4 * (247/100 : ℝ) * ((5/7 : ℝ) * u) ^ 2 * (1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2)) ^ 2 + 2 * (1 - x + 2 * x * ((5/7 : ℝ) * u) ^ 2 + 3/2 * x ^ 2 * ((5/7 : ℝ) * u) ^ 2 * (1 - ((5/7 : ℝ) * u) ^ 2)) * (((5 - 6 * x + x ^ 2) * (1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2) + 4 * x) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2) - 4 * (247/100 : ℝ) * ((5/7 : ℝ) * u) ^ 2 * (1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2)) * ((1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2)) - 4 * (247/100 : ℝ) * (1 - ((5/7 : ℝ) * u) ^ 2) * ((1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2)) ^ 2) =
      (1 - x) ^ 7 * r0 + x * (1 - x) ^ 6 * r1 + x ^ 2 * (1 - x) ^ 5 * r2 + x ^ 3 * (1 - x) ^ 4 * r3 + x ^ 4 * (1 - x) ^ 3 * r4 + x ^ 5 * (1 - x) ^ 2 * r5 + x ^ 6 * (1 - x) * r6 + x ^ 7 * r7 := by
    dsimp [r0, r1, r2, r3, r4, r5, r6, r7]; ring
  have h_nn : 0 ≤ (22146059521600 : ℝ) * (x * (((5 - 6 * x + x ^ 2) * (1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2) + 4 * x) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2) - 4 * (247/100 : ℝ) * ((5/7 : ℝ) * u) ^ 2 * (1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2)) ^ 2 + 2 * (1 - x + 2 * x * ((5/7 : ℝ) * u) ^ 2 + 3/2 * x ^ 2 * ((5/7 : ℝ) * u) ^ 2 * (1 - ((5/7 : ℝ) * u) ^ 2)) * (((5 - 6 * x + x ^ 2) * (1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2) + 4 * x) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2) - 4 * (247/100 : ℝ) * ((5/7 : ℝ) * u) ^ 2 * (1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2)) * ((1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2)) - 4 * (247/100 : ℝ) * (1 - ((5/7 : ℝ) * u) ^ 2) * ((1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2) * (2 + 2 * x - 3/4 * x * ((5/7 : ℝ) * u) ^ 2)) ^ 2) := by rw [h_eq]; positivity
  linarith

private lemma half2_poly_nonneg (a u : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ 3 * ((1 - a + 2 * ((5/7 : ℝ) * u)) ^ 2 + 2 * a * (1 - ((5/7 : ℝ) * u) ^ 2)) * (((593/1000 : ℝ) + (93/1000 : ℝ) * a ^ 1 + (4/125 : ℝ) * a ^ 2 + (3/200 : ℝ) * a ^ 3 + (1/125 : ℝ) * a ^ 4 + (1/200 : ℝ) * a ^ 5) + (1 - 2 * ((5/7 : ℝ) * u) ^ 2) ^ 2 * ((3/100 : ℝ) + (3/250 : ℝ) * a ^ 1 + (1/200 : ℝ) * a ^ 2 + (3/1000 : ℝ) * a ^ 3 + (1/1000 : ℝ) * a ^ 4 + (1/1000 : ℝ) * a ^ 5)) - ((1 - a + 2 * ((5/7 : ℝ) * u)) ^ 2 + 4 * a * (1 - ((5/7 : ℝ) * u) ^ 2)) * (1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2 - 1/8 * ((5/7 : ℝ) * u) ^ 4) := by
  have ham : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  have hum : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  set r0 : ℝ := 102236981 + 208070660 * u - 23049600 * u ^ 2 - 147490000 * u ^ 3 + 32003125 * u ^ 4 + 42437500 * u ^ 5 + 30312500 * u ^ 6
  have hr0 : 0 ≤ r0 := by
    have : r0 = 102236981 * (1 - u) ^ 11 + 1332677451 * u * (1 - u) ^ 10 + 7680690955 * u ^ 2 * (1 - u) ^ 9 + 25877345165 * u ^ 3 * (1 - u) ^ 8 + 56728980455 * u ^ 4 * (1 - u) ^ 7 + 85128896797 * u ^ 5 * (1 - u) ^ 6 + 89460605067 * u ^ 6 * (1 - u) ^ 5 + 66112727105 * u ^ 7 * (1 - u) ^ 4 + 33913959040 * u ^ 8 * (1 - u) ^ 3 + 11638461180 * u ^ 9 * (1 - u) ^ 2 + 2448156366 * u ^ 10 * (1 - u) + 244521166 * u ^ 11 := by dsimp [r0]; ring
    rw [this]; positivity
  set r1 : ℝ := 517420302 + 1102203060 * u + 221492250 * u ^ 2 - 909636000 * u ^ 3 + 179248125 * u ^ 4 + 267225000 * u ^ 5 + 202125000 * u ^ 6
  have hr1 : 0 ≤ r1 := by
    have : r1 = 517420302 * (1 - u) ^ 11 + 6793826382 * u * (1 - u) ^ 10 + 39701639460 * u ^ 2 * (1 - u) ^ 9 + 136057281780 * u ^ 3 * (1 - u) ^ 8 + 303888947985 * u ^ 4 * (1 - u) ^ 7 + 465168324999 * u ^ 5 * (1 - u) ^ 6 + 499341443769 * u ^ 6 * (1 - u) ^ 5 + 377737530135 * u ^ 7 * (1 - u) ^ 4 + 198943884405 * u ^ 8 * (1 - u) ^ 3 + 70355002935 * u ^ 9 * (1 - u) ^ 2 + 15298708047 * u ^ 10 * (1 - u) + 1580077737 * u ^ 11 := by dsimp [r1]; ring
    rw [this]; positivity
  set r2 : ℝ := 1072841231 + 2091126940 * u + 1806632450 * u ^ 2 - 2346120000 * u ^ 3 + 421583750 * u ^ 4 + 704812500 * u ^ 5 + 575437500 * u ^ 6
  have hr2 : 0 ≤ r2 := by
    have : r2 = 1072841231 * (1 - u) ^ 11 + 13892380481 * u * (1 - u) ^ 10 + 81724169555 * u ^ 2 * (1 - u) ^ 9 + 285033087465 * u ^ 3 * (1 - u) ^ 8 + 651664230980 * u ^ 4 * (1 - u) ^ 7 + 1024510970672 * u ^ 5 * (1 - u) ^ 6 + 1132527177552 * u ^ 6 * (1 - u) ^ 5 + 884786358580 * u ^ 7 * (1 - u) ^ 4 + 482934497965 * u ^ 8 * (1 - u) ^ 3 + 177634209455 * u ^ 9 * (1 - u) ^ 2 + 40260403741 * u ^ 10 * (1 - u) + 4326314371 * u ^ 11 := by dsimp [r2]; ring
    rw [this]; positivity
  set r3 : ℝ := 1224608441 + 1185901920 * u + 4892877850 * u ^ 2 - 3244094000 * u ^ 3 + 544083750 * u ^ 4 + 998900000 * u ^ 5 + 906625000 * u ^ 6
  have hr3 : 0 ≤ r3 := by
    have : r3 = 1224608441 * (1 - u) ^ 11 + 14656594771 * u * (1 - u) ^ 10 + 84105361305 * u ^ 2 * (1 - u) ^ 9 + 296217785815 * u ^ 3 * (1 - u) ^ 8 + 697163950280 * u ^ 4 * (1 - u) ^ 7 + 1139783096592 * u ^ 5 * (1 - u) ^ 6 + 1317775512432 * u ^ 6 * (1 - u) ^ 5 + 1081135774080 * u ^ 7 * (1 - u) ^ 4 + 621788279815 * u ^ 8 * (1 - u) ^ 3 + 241503530005 * u ^ 9 * (1 - u) ^ 2 + 57747971951 * u ^ 10 * (1 - u) + 6508902961 * u ^ 11 := by dsimp [r3]; ring
    rw [this]; positivity
  set r4 : ℝ := 956368721 - 1415149400 * u + 6737446100 * u ^ 2 - 2541630000 * u ^ 3 + 428290625 * u ^ 4 + 804562500 * u ^ 5 + 853312500 * u ^ 6
  have hr4 : 0 ≤ r4 := by
    have : r4 = 956368721 * (1 - u) ^ 11 + 9104906531 * u * (1 - u) ^ 10 + 45186231755 * u ^ 2 * (1 - u) ^ 9 + 152214500865 * u ^ 3 * (1 - u) ^ 8 + 368427060155 * u ^ 4 * (1 - u) ^ 7 + 643243404377 * u ^ 5 * (1 - u) ^ 6 + 806486419527 * u ^ 6 * (1 - u) ^ 5 + 720749584405 * u ^ 7 * (1 - u) ^ 4 + 451211650240 * u ^ 8 * (1 - u) ^ 3 + 189896641880 * u ^ 9 * (1 - u) ^ 2 + 48764508706 * u ^ 10 * (1 - u) + 5823201046 * u ^ 11 := by dsimp [r4]; ring
    rw [this]; positivity
  set r5 : ℝ := 644010626 - 2616177620 * u + 5113169600 * u ^ 2 - 1074276000 * u ^ 3 + 220285625 * u ^ 4 + 351225000 * u ^ 5 + 479625000 * u ^ 6
  have hr5 : 0 ≤ r5 := by
    have : r5 = 644010626 * (1 - u) ^ 11 + 4467939266 * u * (1 - u) ^ 10 + 14371977830 * u ^ 2 * (1 - u) ^ 9 + 33478010790 * u ^ 3 * (1 - u) ^ 8 + 74282375405 * u ^ 4 * (1 - u) ^ 7 + 149455351787 * u ^ 5 * (1 - u) ^ 6 + 229569035697 * u ^ 6 * (1 - u) ^ 5 + 247562752855 * u ^ 7 * (1 - u) ^ 4 + 181197976165 * u ^ 8 * (1 - u) ^ 3 + 86377592255 * u ^ 9 * (1 - u) ^ 2 + 24394133461 * u ^ 10 * (1 - u) + 3117862231 * u ^ 11 := by dsimp [r5]; ring
    rw [this]; positivity
  set r6 : ℝ := 345182166 - 1548260840 * u + 2039769550 * u ^ 2 - 192766000 * u ^ 3 + 76685000 * u ^ 4 + 65537500 * u ^ 5 + 148812500 * u ^ 6
  have hr6 : 0 ≤ r6 := by
    have : r6 = 345182166 * (1 - u) ^ 11 + 2248742986 * u * (1 - u) ^ 10 + 5542180280 * u ^ 2 * (1 - u) ^ 9 + 5448479540 * u ^ 3 * (1 - u) ^ 8 + 85074780 * u ^ 4 * (1 - u) ^ 7 + 884910992 * u ^ 5 * (1 - u) ^ 6 + 17680918812 * u ^ 6 * (1 - u) ^ 5 + 36703781680 * u ^ 7 * (1 - u) ^ 4 + 37192352790 * u ^ 8 * (1 - u) ^ 3 + 21429109630 * u ^ 9 * (1 - u) ^ 2 + 6804275876 * u ^ 10 * (1 - u) + 934959876 * u ^ 11 := by dsimp [r6]; ring
    rw [this]; positivity
  set r7 : ℝ := 92707412 - 336140000 * u + 332538500 * u ^ 2 + 15312500 * u ^ 4 + 19500000 * u ^ 6
  have hr7 : 0 ≤ r7 := by
    have : r7 = 92707412 * (1 - u) ^ 11 + 683641532 * u * (1 - u) ^ 10 + 2070046160 * u ^ 2 * (1 - u) ^ 9 + 3163269480 * u ^ 3 * (1 - u) ^ 8 + 2243344460 * u ^ 4 * (1 - u) ^ 7 + 281845844 * u ^ 5 * (1 - u) ^ 6 + 364457844 * u ^ 6 * (1 - u) ^ 5 + 2537334460 * u ^ 7 * (1 - u) ^ 4 + 3624094480 * u ^ 8 * (1 - u) ^ 3 + 2460556160 * u ^ 9 * (1 - u) ^ 2 + 855915532 * u ^ 10 * (1 - u) + 123918412 * u ^ 11 := by dsimp [r7]; ring
    rw [this]; positivity
  have h_eq : (117649000 : ℝ) * (3 * ((1 - a + 2 * ((5/7 : ℝ) * u)) ^ 2 + 2 * a * (1 - ((5/7 : ℝ) * u) ^ 2)) * (((593/1000 : ℝ) + (93/1000 : ℝ) * a ^ 1 + (4/125 : ℝ) * a ^ 2 + (3/200 : ℝ) * a ^ 3 + (1/125 : ℝ) * a ^ 4 + (1/200 : ℝ) * a ^ 5) + (1 - 2 * ((5/7 : ℝ) * u) ^ 2) ^ 2 * ((3/100 : ℝ) + (3/250 : ℝ) * a ^ 1 + (1/200 : ℝ) * a ^ 2 + (3/1000 : ℝ) * a ^ 3 + (1/1000 : ℝ) * a ^ 4 + (1/1000 : ℝ) * a ^ 5)) - ((1 - a + 2 * ((5/7 : ℝ) * u)) ^ 2 + 4 * a * (1 - ((5/7 : ℝ) * u) ^ 2)) * (1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2 - 1/8 * ((5/7 : ℝ) * u) ^ 4)) =
      (1 - a) ^ 7 * r0 + a * (1 - a) ^ 6 * r1 + a ^ 2 * (1 - a) ^ 5 * r2 + a ^ 3 * (1 - a) ^ 4 * r3 + a ^ 4 * (1 - a) ^ 3 * r4 + a ^ 5 * (1 - a) ^ 2 * r5 + a ^ 6 * (1 - a) * r6 + a ^ 7 * r7 := by
    dsimp [r0, r1, r2, r3, r4, r5, r6, r7]; ring
  have h_nn : 0 ≤ (117649000 : ℝ) * (3 * ((1 - a + 2 * ((5/7 : ℝ) * u)) ^ 2 + 2 * a * (1 - ((5/7 : ℝ) * u) ^ 2)) * (((593/1000 : ℝ) + (93/1000 : ℝ) * a ^ 1 + (4/125 : ℝ) * a ^ 2 + (3/200 : ℝ) * a ^ 3 + (1/125 : ℝ) * a ^ 4 + (1/200 : ℝ) * a ^ 5) + (1 - 2 * ((5/7 : ℝ) * u) ^ 2) ^ 2 * ((3/100 : ℝ) + (3/250 : ℝ) * a ^ 1 + (1/200 : ℝ) * a ^ 2 + (3/1000 : ℝ) * a ^ 3 + (1/1000 : ℝ) * a ^ 4 + (1/1000 : ℝ) * a ^ 5)) - ((1 - a + 2 * ((5/7 : ℝ) * u)) ^ 2 + 4 * a * (1 - ((5/7 : ℝ) * u) ^ 2)) * (1 + ((5/7 : ℝ) * u) - 1/2 * ((5/7 : ℝ) * u) ^ 2 - 1/8 * ((5/7 : ℝ) * u) ^ 4)) := by rw [h_eq]; positivity
  linarith

/-! ### Section 6: Half 1 (p = 1 bound) -/

private noncomputable def hTerm (A B y : ℝ) : ℝ :=
  1 / (Real.sqrt ((1 - y) ^ 2 * A + y * B) + (1 - y) * Real.sqrt A)

private lemma hTerm_mono_of_le {A B x y : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hBA : B ≤ 4 * A) (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx1 : x < 1) :
    hTerm A B y ≤ hTerm A B x := by
  unfold hTerm
  have h1y : 0 < 1 - y := by linarith
  have h1x : 0 < 1 - x := by linarith
  have hx0 : 0 ≤ x := le_trans hy0 hyx
  have hqy : 0 < (1 - y) ^ 2 * A + y * B := by positivity
  have hqx : 0 < (1 - x) ^ 2 * A + x * B := by positivity
  have hd_x_pos : 0 < Real.sqrt ((1 - x) ^ 2 * A + x * B) + (1 - x) * Real.sqrt A := by positivity
  apply one_div_le_one_div_of_le hd_x_pos
  -- Need: sqrt q(x) <= sqrt q(y) + (x - y) * sqrt A
  have hstep : 0 ≤ (Real.sqrt ((1 - y) ^ 2 * A + y * B) + (x - y) * Real.sqrt A) ^ 2 -
      ((1 - x) ^ 2 * A + x * B) := by
    have hsq_y : Real.sqrt ((1 - y) ^ 2 * A + y * B) ^ 2 = (1 - y) ^ 2 * A + y * B :=
      Real.sq_sqrt hqy.le
    have hsq_A : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
    have hkey : B - 2 * (1 - y) * A ≤ 2 * Real.sqrt A * Real.sqrt ((1 - y) ^ 2 * A + y * B) := by
      have hsq_diff : (2 * Real.sqrt A * Real.sqrt ((1 - y) ^ 2 * A + y * B)) ^ 2 -
          (B - 2 * (1 - y) * A) ^ 2 = B * (4 * A - B) := by
        have hmul : (2 * Real.sqrt A * Real.sqrt ((1 - y) ^ 2 * A + y * B)) ^ 2 =
            4 * (Real.sqrt A ^ 2) * (Real.sqrt ((1 - y) ^ 2 * A + y * B) ^ 2) := by ring
        rw [hmul, hsq_A, hsq_y]; ring
      have hnn : 0 ≤ 2 * Real.sqrt A * Real.sqrt ((1 - y) ^ 2 * A + y * B) := by positivity
      nlinarith [mul_nonneg hB (sub_nonneg.mpr hBA)]
    have hexp : (Real.sqrt ((1 - y) ^ 2 * A + y * B) + (x - y) * Real.sqrt A) ^ 2 -
        ((1 - x) ^ 2 * A + x * B) =
        (x - y) * (2 * Real.sqrt A * Real.sqrt ((1 - y) ^ 2 * A + y * B) - (B - 2 * (1 - y) * A)) := by
      linear_combination hsq_y + (x - y) ^ 2 * hsq_A
    rw [hexp]
    exact mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr hkey)
  have hle_sq : Real.sqrt ((1 - x) ^ 2 * A + x * B) ^ 2 ≤
      (Real.sqrt ((1 - y) ^ 2 * A + y * B) + (x - y) * Real.sqrt A) ^ 2 := by
    rw [Real.sq_sqrt hqx.le]; linarith
  have hrhs_nn : 0 ≤ Real.sqrt ((1 - y) ^ 2 * A + y * B) + (x - y) * Real.sqrt A := by
    have : 0 ≤ x - y := sub_nonneg.mpr hyx
    positivity
  have hle : Real.sqrt ((1 - x) ^ 2 * A + x * B) ≤
      Real.sqrt ((1 - y) ^ 2 * A + y * B) + (x - y) * Real.sqrt A := by
    nlinarith [Real.sqrt_nonneg ((1 - x) ^ 2 * A + x * B)]
  linarith

private lemma hTerm_convex_of_ge {A B x y : ℝ}
    (hA : 0 < A) (hAB : 4 * A ≤ B) (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx0 : 0 < x) (hx1 : x < 1) :
    hTerm A B y ≤ (1 - y / x) * hTerm A B 0 + (y / x) * hTerm A B x := by
  set t := y / x
  have ht0 : 0 ≤ t := div_nonneg hy0 hx0.le
  have ht1 : t ≤ 1 := (div_le_one hx0).mpr hyx
  have hyt : y = t * x := (div_mul_cancel₀ y hx0.ne').symm
  have h1y : 0 < 1 - y := by linarith
  have h1x : 0 < 1 - x := by linarith
  have hB : 0 ≤ B := by linarith
  have hqy : 0 < (1 - y) ^ 2 * A + y * B := by positivity
  have hqx : 0 < (1 - x) ^ 2 * A + x * B := by positivity
  set d0 := Real.sqrt ((1 - 0) ^ 2 * A + 0 * B) + (1 - 0) * Real.sqrt A
  set dx := Real.sqrt ((1 - x) ^ 2 * A + x * B) + (1 - x) * Real.sqrt A
  set dy := Real.sqrt ((1 - y) ^ 2 * A + y * B) + (1 - y) * Real.sqrt A
  have hd0_eq : d0 = 2 * Real.sqrt A := by dsimp only [d0]; ring_nf
  have hd0_pos : 0 < d0 := by rw [hd0_eq]; positivity
  have hdx_pos : 0 < dx := by dsimp only [dx]; positivity
  have hconc : (1 - t) * d0 + t * dx ≤ dy := by
    have hqx_ge : (1 + x) * Real.sqrt A ≤ Real.sqrt ((1 - x) ^ 2 * A + x * B) := by
      have hsq_A : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
      have h1 : ((1 + x) * Real.sqrt A) ^ 2 ≤ (1 - x) ^ 2 * A + x * B := by
        have : ((1 + x) * Real.sqrt A) ^ 2 = (1 + x) ^ 2 * Real.sqrt A ^ 2 := by ring
        rw [this, hsq_A]; nlinarith
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 + x) * Real.sqrt A)]
      exact Real.sqrt_le_sqrt h1
    have hdiff_sq : x ^ 2 * A ≤ (Real.sqrt ((1 - x) ^ 2 * A + x * B) - Real.sqrt A) ^ 2 := by
      have h1 : x * Real.sqrt A ≤ Real.sqrt ((1 - x) ^ 2 * A + x * B) - Real.sqrt A := by linarith
      have h2 : (x * Real.sqrt A) ^ 2 ≤ (Real.sqrt ((1 - x) ^ 2 * A + x * B) - Real.sqrt A) ^ 2 := by
        nlinarith [mul_nonneg hx0.le (Real.sqrt_nonneg A)]
      have h3 : (x * Real.sqrt A) ^ 2 = x ^ 2 * A := by
        rw [mul_pow, Real.sq_sqrt hA.le]
      linarith
    have hsq_id : ((1 - y) ^ 2 * A + y * B) -
        ((1 - t) * Real.sqrt A + t * Real.sqrt ((1 - x) ^ 2 * A + x * B)) ^ 2 =
        t * (1 - t) * ((Real.sqrt ((1 - x) ^ 2 * A + x * B) - Real.sqrt A) ^ 2 - x ^ 2 * A) := by
      have hsq_A : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
      have hsq_qx : Real.sqrt ((1 - x) ^ 2 * A + x * B) ^ 2 = (1 - x) ^ 2 * A + x * B :=
        Real.sq_sqrt hqx.le
      rw [hyt]
      linear_combination -(1 - t) * hsq_A - t * hsq_qx
    have hle_sq : ((1 - t) * Real.sqrt A + t * Real.sqrt ((1 - x) ^ 2 * A + x * B)) ^ 2 ≤
        (1 - y) ^ 2 * A + y * B := by
      have : 0 ≤ t * (1 - t) * ((Real.sqrt ((1 - x) ^ 2 * A + x * B) - Real.sqrt A) ^ 2 - x ^ 2 * A) :=
        mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sub_nonneg.mpr hdiff_sq)
      linarith
    have hsq_le : (1 - t) * Real.sqrt A + t * Real.sqrt ((1 - x) ^ 2 * A + x * B) ≤
        Real.sqrt ((1 - y) ^ 2 * A + y * B) := by
      have hnn : 0 ≤ (1 - t) * Real.sqrt A + t * Real.sqrt ((1 - x) ^ 2 * A + x * B) := by
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
        positivity
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt hle_sq
    have hlin : (1 - y) * Real.sqrt A = (1 - t) * Real.sqrt A + t * ((1 - x) * Real.sqrt A) := by
      rw [hyt]; ring
    dsimp only [dy, dx]
    rw [hd0_eq, hlin]
    linarith
  have hcomb_pos : 0 < (1 - t) * d0 + t * dx := by
    by_cases ht0' : t = 0
    · rw [ht0']; simpa using hd0_pos
    · have : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      nlinarith
  have hinv_le : 1 / ((1 - t) * d0 + t * dx) ≤ (1 - t) * (1 / d0) + t * (1 / dx) := by
    have hdiff : (1 - t) * (1 / d0) + t * (1 / dx) - 1 / ((1 - t) * d0 + t * dx) =
        t * (1 - t) * (d0 - dx) ^ 2 / (d0 * dx * ((1 - t) * d0 + t * dx)) := by
      field_simp [hd0_pos.ne', hdx_pos.ne', hcomb_pos.ne']
      ring
    have hnn : 0 ≤ t * (1 - t) * (d0 - dx) ^ 2 / (d0 * dx * ((1 - t) * d0 + t * dx)) := by
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      positivity
    linarith
  have hstep1 : 1 / dy ≤ 1 / ((1 - t) * d0 + t * dx) := one_div_le_one_div_of_le hcomb_pos hconc
  change 1 / dy ≤ (1 - t) * (1 / d0) + t * (1 / dx)
  linarith

private lemma gq_le_PAltDiv {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    gq q r ≤ PAltDiv q r := by
  have hD1_p : 0 < D1 q r := D1_pos hq0 hr0 hr1
  have hD2_p : 0 < D2 q r := D2_pos hq1 hr0 hr1
  have ⟨hS_gt1, _, _⟩ := SVal_bounds hq0 hq1
  have hS_pos : 0 < SVal q := by linarith
  set u := D1 q r + D2 q r
  set v := D1 q r * D2 q r
  set x := r ^ 2
  set S := SVal q
  have hS_gt1' : 1 < S := hS_gt1
  have hS_pos' : 0 < S := hS_pos
  have hu_ge2 : 2 ≤ u := D1_add_D2_ge_two hq0.le hq1.le hr0 hr1
  have hv_pos : 0 < v := mul_pos hD1_p hD2_p
  have hd1 := D1_sq (r := r) hq0.le
  have hd2 := D2_sq (r := r) hq1.le
  have h2v : 2 * v = u ^ 2 - 2 * (1 + x ^ 2) := by
    dsimp only [u, v, x]; nlinarith [hd1, hd2]
  have hv_le : v ≤ 1 + x ^ 2 := by
    have : 0 ≤ (D1 q r - D2 q r) ^ 2 := sq_nonneg _
    dsimp only [v, x]; nlinarith [hd1, hd2]
  have hgq_eq : gq q r = (1 - x ^ 2) * u / (2 * v) := by
    dsimp only [gq, u, v, x]; field_simp [hD1_p.ne', hD2_p.ne']; ring
  have hident : 4 * S * v * (PAltDiv q r - gq q r) = 2 * (u - 2) * (S * (u + 1 + x ^ 2) - v) := by
    have hP_eq : PAltDiv q r = 1 - (u - 2) / (2 * S) := rfl
    rw [hP_eq, hgq_eq]
    field_simp [hS_pos'.ne', hv_pos.ne']
    rw [show v = (u ^ 2 - 2 * (1 + x ^ 2)) / 2 by linarith [h2v]]
    ring
  have hnn : 0 ≤ 2 * (u - 2) * (S * (u + 1 + x ^ 2) - v) := by
    apply mul_nonneg (by linarith)
    have h1 : 1 * (1 + x ^ 2) ≤ S * (u + 1 + x ^ 2) :=
      mul_le_mul hS_gt1'.le (by linarith) (by positivity) hS_pos'.le
    linarith [hv_le]
  have hden_pos : 0 < 4 * S * v := by positivity
  have hprod_nn : 0 ≤ 4 * S * v * (PAltDiv q r - gq q r) := by rw [hident]; exact hnn
  have hsub := nonneg_of_mul_nonneg_right hprod_nn hden_pos
  linarith

private lemma half1_chk0 {q r : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) (hr0 : 0 < r) (hr1 : r < 1) :
    4 * (247 / 100 : ℝ) * (1 - r ^ 2) * (1 - q) *
        hTerm (D1 q r ^ 2) (4 * (247 / 100 : ℝ) * (1 - r ^ 2) ^ 2 * (1 - q)) 0 +
      4 * (247 / 100 : ℝ) * (1 - r ^ 2) * q *
        hTerm (D2 q r ^ 2) (4 * (247 / 100 : ℝ) * (1 - r ^ 2) ^ 2 * q) 0 ≤
      4 * PAltDiv q r + gq q r := by
  have hq1_lt : q < 1 := by linarith
  have hD1_p : 0 < D1 q r := D1_pos hq0 hr0.le hr1.le
  have hD2_p : 0 < D2 q r := D2_pos hq1_lt hr0.le hr1.le
  have hT1 : hTerm (D1 q r ^ 2) (4 * (247 / 100 : ℝ) * (1 - r ^ 2) ^ 2 * (1 - q)) 0 = 1 / (2 * D1 q r) := by
    unfold hTerm; rw [sub_zero, one_pow, one_mul, zero_mul, add_zero, Real.sqrt_sq hD1_p.le]; ring
  have hT2 : hTerm (D2 q r ^ 2) (4 * (247 / 100 : ℝ) * (1 - r ^ 2) ^ 2 * q) 0 = 1 / (2 * D2 q r) := by
    unfold hTerm; rw [sub_zero, one_pow, one_mul, zero_mul, add_zero, Real.sqrt_sq hD2_p.le]; ring
  rw [hT1, hT2]
  set x := r ^ 2
  have hx0 : 0 ≤ x := sq_nonneg r
  have hx1 : x ≤ 1 := by dsimp only [x]; nlinarith only [hr0, hr1]
  have hd1 := D1_sq (r := r) hq0.le
  have hd2 := D2_sq (r := r) hq1_lt.le
  have hu2 : 2 ≤ D1 q r + D2 q r := D1_add_D2_ge_two hq0.le hq1_lt.le hr0.le hr1.le
  have hkey_mul : (1 - 2 * q) * (D2 q r - D1 q r) ≤ x * (D1 q r + D2 q r) := by
    have hsq_diff : (D2 q r + D1 q r) * (D2 q r - D1 q r) = 4 * x * (1 - 2 * q) := by
      dsimp only [x]; nlinarith [hd1, hd2]
    have h1 : (D2 q r + D1 q r) * ((1 - 2 * q) * (D2 q r - D1 q r)) = 4 * x * (1 - 2 * q) ^ 2 := by
      linear_combination (1 - 2 * q) * hsq_diff
    have h2 : 4 * x * (1 - 2 * q) ^ 2 ≤ x * (D1 q r + D2 q r) ^ 2 := by
      have hq_sq : (1 - 2 * q) ^ 2 ≤ 1 := by nlinarith only [hq0, hq1]
      have h4 : 4 * (1 - 2 * q) ^ 2 ≤ (D1 q r + D2 q r) ^ 2 := by nlinarith only [hu2, hq_sq]
      have hmul := mul_le_mul_of_nonneg_left h4 hx0
      linarith
    have hsum_pos : 0 < D2 q r + D1 q r := by linarith
    have hdiff_nn : 0 ≤ (D2 q r + D1 q r) * (x * (D1 q r + D2 q r) - (1 - 2 * q) * (D2 q r - D1 q r)) := by
      linarith [h1, h2]
    have hsub := nonneg_of_mul_nonneg_right hdiff_nn hsum_pos
    linarith
  have hfrac : (1 - q) / D1 q r + q / D2 q r ≤ ((1 + x) / 2) * (1 / D1 q r + 1 / D2 q r) := by
    have hdiff : ((1 + x) / 2) * (1 / D1 q r + 1 / D2 q r) - ((1 - q) / D1 q r + q / D2 q r) =
        (x * (D1 q r + D2 q r) - (1 - 2 * q) * (D2 q r - D1 q r)) / (2 * D1 q r * D2 q r) := by
      field_simp [hD1_p.ne', hD2_p.ne']; ring
    have hnn : 0 ≤ (x * (D1 q r + D2 q r) - (1 - 2 * q) * (D2 q r - D1 q r)) / (2 * D1 q r * D2 q r) :=
      div_nonneg (sub_nonneg.mpr hkey_mul) (by positivity)
    linarith
  have hlhs_le : 4 * (247 / 100 : ℝ) * (1 - x) * (1 - q) * (1 / (2 * D1 q r)) +
      4 * (247 / 100 : ℝ) * (1 - x) * q * (1 / (2 * D2 q r)) ≤ 5 * gq q r := by
    have h1 : 4 * (247 / 100 : ℝ) * (1 - x) * (1 - q) * (1 / (2 * D1 q r)) +
        4 * (247 / 100 : ℝ) * (1 - x) * q * (1 / (2 * D2 q r)) =
        2 * (247 / 100 : ℝ) * (1 - x) * ((1 - q) / D1 q r + q / D2 q r) := by ring
    rw [h1]
    have h2 : 2 * (247 / 100 : ℝ) * (1 - x) * ((1 - q) / D1 q r + q / D2 q r) ≤
        2 * (247 / 100 : ℝ) * (1 - x) * (((1 + x) / 2) * (1 / D1 q r + 1 / D2 q r)) := by
      apply mul_le_mul_of_nonneg_left hfrac
      linarith
    have h3 : (1 - x) * (((1 + x) / 2) * (1 / D1 q r + 1 / D2 q r)) = gq q r := by
      unfold gq; dsimp only [x]; ring
    have hgq_nn : 0 ≤ gq q r := by
      unfold gq
      have : 0 ≤ 1 - r ^ 4 := one_sub_pow_four_nonneg hr0.le hr1.le
      positivity
    linarith [h2, h3]
  have hgp := gq_le_PAltDiv hq0 hq1_lt hr0.le hr1.le
  linarith

private lemma h2_at_x_le {q r : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) (hr0 : 0 < r) (hr1 : r < 1) :
    4 * (247 / 100 : ℝ) * (1 - r ^ 2) * q *
        hTerm (D2 q r ^ 2) (4 * (247 / 100 : ℝ) * (1 - r ^ 2) ^ 2 * q) (r ^ 2) ≤
      4 * (247 / 100 : ℝ) * q / (2 + 2 * r ^ 2 - 3 / 4 * r ^ 2 * q) := by
  set x := r ^ 2
  have hx0 : 0 < x := sq_pos_of_pos hr0
  have hx1 : x < 1 := by dsimp only [x]; nlinarith only [hr0, hr1]
  have hq1_lt : q < 1 := by linarith
  have hD2_p : 0 < D2 q r := D2_pos hq1_lt hr0.le hr1.le
  have hd2 := D2_sq (r := r) hq1_lt.le
  have h1x : 0 < 1 - x := by linarith
  have hxq : x * q ≤ 1 / 2 := by nlinarith only [hx0, hx1, hq0, hq1]
  have hL2 : 1 + x - 2 * x * q ≤ D2 q r := by
    have hnn : 0 ≤ 1 + x - 2 * x * q := by linarith [hx0, hxq]
    have hsq : (1 + x - 2 * x * q) ^ 2 ≤ D2 q r ^ 2 := by
      rw [hd2]
      change (1 + x - 2 * x * q) ^ 2 ≤ (1 - x) ^ 2 + 4 * x * (1 - q)
      have hdiff : ((1 - x) ^ 2 + 4 * x * (1 - q)) - (1 + x - 2 * x * q) ^ 2 =
          4 * x ^ 2 * q * (1 - q) := by ring
      have hnn_d : 0 ≤ 4 * x ^ 2 * q * (1 - q) := by
        have : 0 ≤ 1 - q := by linarith
        positivity
      linarith
    nlinarith only [hsq, hnn, hD2_p]
  have hS2 : 1 + x + 5 / 4 * x * q ≤ Real.sqrt (D2 q r ^ 2 + 4 * (247 / 100 : ℝ) * x * q) := by
    have hnn : 0 ≤ 1 + x + 5 / 4 * x * q := by positivity
    have hsq : (1 + x + 5 / 4 * x * q) ^ 2 ≤ D2 q r ^ 2 + 4 * (247 / 100 : ℝ) * x * q := by
      rw [hd2]
      change (1 + x + 5 / 4 * x * q) ^ 2 ≤ (1 - x) ^ 2 + 4 * x * (1 - q) + 4 * (247 / 100 : ℝ) * x * q
      have hdiff : ((1 - x) ^ 2 + 4 * x * (1 - q) + 4 * (247 / 100 : ℝ) * x * q) -
          (1 + x + 5 / 4 * x * q) ^ 2 =
          x * q * (147 / 25 - 5 / 2 * (1 + x) - 25 / 16 * (x * q)) := by ring
      have hfac : 0 ≤ 147 / 25 - 5 / 2 * (1 + x) - 25 / 16 * (x * q) := by linarith [hx1, hxq]
      have hnn_d : 0 ≤ x * q * (147 / 25 - 5 / 2 * (1 + x) - 25 / 16 * (x * q)) :=
        mul_nonneg (mul_nonneg hx0.le hq0.le) hfac
      linarith
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hsq
  have hden_eq : Real.sqrt ((1 - x) ^ 2 * D2 q r ^ 2 + x * (4 * (247 / 100 : ℝ) * (1 - x) ^ 2 * q)) +
      (1 - x) * Real.sqrt (D2 q r ^ 2) =
      (1 - x) * (Real.sqrt (D2 q r ^ 2 + 4 * (247 / 100 : ℝ) * x * q) + D2 q r) := by
    have hfac : (1 - x) ^ 2 * D2 q r ^ 2 + x * (4 * (247 / 100 : ℝ) * (1 - x) ^ 2 * q) =
        (1 - x) ^ 2 * (D2 q r ^ 2 + 4 * (247 / 100 : ℝ) * x * q) := by ring
    rw [hfac, Real.sqrt_mul (sq_nonneg (1 - x)), Real.sqrt_sq h1x.le, Real.sqrt_sq hD2_p.le]
    ring
  unfold hTerm
  rw [hden_eq]
  have hsum_ge : 2 + 2 * x - 3 / 4 * x * q ≤ Real.sqrt (D2 q r ^ 2 + 4 * (247 / 100 : ℝ) * x * q) + D2 q r := by
    linarith
  have hH2_pos : 0 < 2 + 2 * x - 3 / 4 * x * q := by linarith [hx0, hxq]
  have hsimp : 4 * (247 / 100 : ℝ) * (1 - x) * q *
      (1 / ((1 - x) * (Real.sqrt (D2 q r ^ 2 + 4 * (247 / 100 : ℝ) * x * q) + D2 q r))) =
      4 * (247 / 100 : ℝ) * q / (Real.sqrt (D2 q r ^ 2 + 4 * (247 / 100 : ℝ) * x * q) + D2 q r) := by
    field_simp [h1x.ne']
  rw [hsimp]
  exact div_le_div_of_nonneg_left (by positivity) hH2_pos hsum_ge

private lemma half1_chk2 {q r : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) (hr0 : 0 < r) (hr1 : r < 1) :
    4 * (247 / 100 : ℝ) * (1 - r ^ 2) * (1 - q) *
        hTerm (D1 q r ^ 2) (4 * (247 / 100 : ℝ) * (1 - r ^ 2) ^ 2 * (1 - q)) 0 +
      4 * (247 / 100 : ℝ) * (1 - r ^ 2) * q *
        hTerm (D2 q r ^ 2) (4 * (247 / 100 : ℝ) * (1 - r ^ 2) ^ 2 * q) (r ^ 2) ≤
      4 * PAltDiv q r + gq q r := by
  set x := r ^ 2
  set t := Real.sqrt q
  have hx0 : 0 < x := sq_pos_of_pos hr0
  have hx1 : x < 1 := by dsimp only [x]; nlinarith only [hr0, hr1]
  have hq1_lt : q < 1 := by linarith
  have ht0 : 0 < t := Real.sqrt_pos.mpr hq0
  have ht_sq : t ^ 2 = q := Real.sq_sqrt hq0.le
  have ht_le : t ≤ 5 / 7 := by nlinarith only [ht0, ht_sq, hq1]
  have hxq : x * q ≤ 1 / 2 := by nlinarith only [hx0, hx1, hq0, hq1]
  have hD1_p : 0 < D1 q r := D1_pos hq0 hr0.le hr1.le
  have hD2_p : 0 < D2 q r := D2_pos hq1_lt hr0.le hr1.le
  have hd1 := D1_sq (r := r) hq0.le
  have hd2 := D2_sq (r := r) hq1_lt.le
  have hT1 : hTerm (D1 q r ^ 2) (4 * (247 / 100 : ℝ) * (1 - x) ^ 2 * (1 - q)) 0 = 1 / (2 * D1 q r) := by
    unfold hTerm; rw [sub_zero, one_pow, one_mul, zero_mul, add_zero, Real.sqrt_sq hD1_p.le]; ring
  rw [hT1]
  have hh2 := h2_at_x_le hq0 hq1 hr0 hr1
  set L1 := 1 - x + 2 * x * q
  set U1 := 1 - x + 2 * x * t
  set D2u := 1 + x - x * q
  set H2d := 2 + 2 * x - 3 / 4 * x * q
  set Slb := 1 + t - 5 / 8 * q
  have hL1_le : L1 ≤ D1 q r := by
    have hnn : 0 ≤ L1 := by
      dsimp only [L1]
      have : 0 ≤ 1 - x := by linarith
      positivity
    have hsq : L1 ^ 2 ≤ D1 q r ^ 2 := by
      rw [hd1]
      change L1 ^ 2 ≤ (1 - x) ^ 2 + 4 * x * q
      have hdiff : ((1 - x) ^ 2 + 4 * x * q) - L1 ^ 2 = 4 * x ^ 2 * q * (1 - q) := by
        dsimp only [L1]; ring
      have hnn_d : 0 ≤ 4 * x ^ 2 * q * (1 - q) := by
        have : 0 ≤ 1 - q := by linarith
        positivity
      linarith
    nlinarith only [hsq, hnn, hD1_p]
  have hU1_ge : D1 q r ≤ U1 := by
    have hnn : 0 ≤ U1 := by
      dsimp only [U1]
      have : 0 ≤ 1 - x := by linarith
      positivity
    have hsq : D1 q r ^ 2 ≤ U1 ^ 2 := by
      rw [hd1]
      change (1 - x) ^ 2 + 4 * x * q ≤ U1 ^ 2
      have hdiff : U1 ^ 2 - ((1 - x) ^ 2 + 4 * x * q) = 4 * x * (1 - x) * t * (1 - t) := by
        dsimp only [U1]; rw [← ht_sq]; ring
      have hnn_d : 0 ≤ 4 * x * (1 - x) * t * (1 - t) := by
        have : 0 ≤ 1 - x := by linarith
        have : 0 ≤ 1 - t := by linarith
        positivity
      linarith
    nlinarith only [hsq, hnn, hD1_p]
  have hD2_le : D2 q r ≤ D2u := by
    have hnn : 0 ≤ D2u := by dsimp only [D2u]; linarith [hx0, hxq]
    have hsq : D2 q r ^ 2 ≤ D2u ^ 2 := by
      rw [hd2]
      change (1 - x) ^ 2 + 4 * x * (1 - q) ≤ D2u ^ 2
      have hdiff : D2u ^ 2 - ((1 - x) ^ 2 + 4 * x * (1 - q)) = x * q * (2 * (1 - x) + x * q) := by
        dsimp only [D2u]; ring
      have hnn_d : 0 ≤ x * q * (2 * (1 - x) + x * q) := by
        have : 0 ≤ 1 - x := by linarith
        positivity
      linarith
    nlinarith only [hsq, hnn, hD2_p]
  have hD2_le1x : D2 q r ≤ 1 + x := by
    have : D2u ≤ 1 + x := by
      dsimp only [D2u]
      have : 0 ≤ x * q := by positivity
      linarith
    linarith
  have hS_ge : Slb ≤ SVal q := by
    unfold SVal
    have h1 : 1 - 5 / 8 * q ≤ Real.sqrt (1 - q) := by
      have hnn : 0 ≤ 1 - 5 / 8 * q := by linarith
      have hsq : (1 - 5 / 8 * q) ^ 2 ≤ 1 - q := by nlinarith only [hq0, hq1]
      rw [← Real.sqrt_sq hnn]; exact Real.sqrt_le_sqrt hsq
    dsimp only [Slb, t]; linarith
  have hSlb_pos : 0 < Slb := by dsimp only [Slb]; linarith [ht0, hq1]
  have hH2d_pos : 0 < H2d := by dsimp only [H2d]; linarith [hx0, hxq]
  have hS_pos : 0 < SVal q := by linarith
  have hL1_lt_U1 : L1 < U1 := by
    have hqt : q < t := by nlinarith only [ht0, ht_sq, hq1]
    have hmul := mul_lt_mul_of_pos_left hqt (by linarith : 0 < 2 * x)
    dsimp only [L1, U1]; linarith
  -- Step 1: reduce using hD2_le, hS_ge, hD2_le1x, hh2
  have hsum_ge2 : 2 ≤ D1 q r + D2u := by
    have : 2 ≤ L1 + D2u := by
      dsimp only [L1, D2u]
      have : 0 ≤ x * q := by positivity
      linarith
    linarith
  have hPAlt_ge : 4 - 2 * (D1 q r + D2u - 2) / Slb ≤ 4 * PAltDiv q r := by
    unfold PAltDiv
    have h1 : (D1 q r + D2 q r - 2) / SVal q ≤ (D1 q r + D2u - 2) / SVal q :=
      div_le_div_of_nonneg_right (by linarith) hS_pos.le
    have h2 : (D1 q r + D2u - 2) / SVal q ≤ (D1 q r + D2u - 2) / Slb :=
      div_le_div_of_nonneg_left (by linarith) hSlb_pos hS_ge
    have hrew1 : 4 * (1 - (D1 q r + D2 q r - 2) / (2 * SVal q)) =
        4 - 2 * ((D1 q r + D2 q r - 2) / SVal q) := by ring
    have hrew2 : 4 - 2 * (D1 q r + D2u - 2) / Slb =
        4 - 2 * ((D1 q r + D2u - 2) / Slb) := by ring
    linarith
  have hgq_ge : (1 - x ^ 2) / (2 * D1 q r) + (1 - x) / 2 ≤ gq q r := by
    unfold gq
    have h1 : (1 - x) / 2 ≤ ((1 - x ^ 2) / 2) * (1 / D2 q r) := by
      have h1x_pos : 0 < 1 + x := by linarith
      have hdiv : 1 / (1 + x) ≤ 1 / D2 q r := one_div_le_one_div_of_le hD2_p hD2_le1x
      have hmul : ((1 - x ^ 2) / 2) * (1 / (1 + x)) = (1 - x) / 2 := by
        field_simp [h1x_pos.ne']; ring
      have hnn : 0 ≤ (1 - x ^ 2) / 2 := by nlinarith only [hx0, hx1]
      have hstep := mul_le_mul_of_nonneg_left hdiv hnn
      linarith
    have hx2_eq : r ^ 4 = x ^ 2 := by dsimp only [x]; ring
    rw [hx2_eq]
    have hrew : ((1 - x ^ 2) / 2) * (1 / D1 q r + 1 / D2 q r) =
        (1 - x ^ 2) / (2 * D1 q r) + ((1 - x ^ 2) / 2) * (1 / D2 q r) := by ring
    linarith
  -- Step 2: quadratic positivity at d = D1 q r via endpoints L1 and U1
  let Fq : ℝ → ℝ := fun d =>
    (9 - x) * Slb * H2d * d - 4 * (d + D2u - 2) * H2d * d -
      8 * (247 / 100 : ℝ) * q * Slb * d -
      (1 - x) * (4 * (247 / 100 : ℝ) * (1 - q) - 1 - x) * Slb * H2d
  set u := (7 / 5 : ℝ) * t
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by dsimp only [u]; linarith
  have htu : (5 / 7 : ℝ) * u = t := by dsimp only [u]; ring
  have hFL1 : 0 ≤ Fq L1 := by
    have h := chk2_L1_nonneg x u hx0.le hx1.le hu0 hu1
    rw [htu, ht_sq] at h
    exact h
  have hFU1 : 0 ≤ Fq U1 := by
    have h := chk2_U1_nonneg x u hx0.le hx1.le hu0 hu1
    rw [htu, ht_sq] at h
    exact h
  have hF_id : (U1 - L1) * Fq (D1 q r) =
      (U1 - D1 q r) * Fq L1 + (D1 q r - L1) * Fq U1 +
      4 * H2d * (U1 - L1) * (D1 q r - L1) * (U1 - D1 q r) := by
    dsimp only [Fq]; ring
  have hFD1 : 0 ≤ Fq (D1 q r) := by
    have hprod : 0 ≤ (U1 - L1) * Fq (D1 q r) := by
      rw [hF_id]
      have h1 : 0 ≤ (U1 - D1 q r) * Fq L1 := mul_nonneg (sub_nonneg.mpr hU1_ge) hFL1
      have h2 : 0 ≤ (D1 q r - L1) * Fq U1 := mul_nonneg (sub_nonneg.mpr hL1_le) hFU1
      have h3 : 0 ≤ 4 * H2d * (U1 - L1) * (D1 q r - L1) * (U1 - D1 q r) := by
        have := sub_nonneg.mpr hL1_le
        have := sub_nonneg.mpr hU1_ge
        have : 0 ≤ U1 - L1 := by linarith
        positivity
      linarith
    exact nonneg_of_mul_nonneg_right hprod (by linarith)
  have hfinal : 4 * (247 / 100 : ℝ) * (1 - x) * (1 - q) * (1 / (2 * D1 q r)) +
      4 * (247 / 100 : ℝ) * q / H2d ≤
      4 - 2 * (D1 q r + D2u - 2) / Slb + (1 - x ^ 2) / (2 * D1 q r) + (1 - x) / 2 := by
    have hdiff : (4 - 2 * (D1 q r + D2u - 2) / Slb + (1 - x ^ 2) / (2 * D1 q r) + (1 - x) / 2) -
        (4 * (247 / 100 : ℝ) * (1 - x) * (1 - q) * (1 / (2 * D1 q r)) +
          4 * (247 / 100 : ℝ) * q / H2d) =
        Fq (D1 q r) / (2 * Slb * H2d * D1 q r) := by
      dsimp only [Fq]
      field_simp [hSlb_pos.ne', hH2d_pos.ne', hD1_p.ne']
      ring
    have hnn : 0 ≤ Fq (D1 q r) / (2 * Slb * H2d * D1 q r) := div_nonneg hFD1 (by positivity)
    linarith
  linarith [hh2, hPAlt_ge, hgq_ge, hfinal]

private lemma gq_ge_one_sub_sq {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    1 - r ^ 2 ≤ gq q r := by
  have hD1_p : 0 < D1 q r := D1_pos hq0 hr0 hr1
  have hD2_p : 0 < D2 q r := D2_pos hq1 hr0 hr1
  have hd1 := D1_sq (r := r) hq0.le
  have hd2 := D2_sq (r := r) hq1.le
  set x := r ^ 2
  have hx0 : 0 ≤ x := sq_nonneg r
  have hx1 : x ≤ 1 := by dsimp only [x]; nlinarith only [hr0, hr1]
  have hsum_sq : D1 q r ^ 2 + D2 q r ^ 2 = 2 * (1 + x ^ 2) := by
    dsimp only [x]; nlinarith [hd1, hd2]
  have hprod_le : D1 q r * D2 q r ≤ 1 + x ^ 2 := by
    have : 0 ≤ (D1 q r - D2 q r) ^ 2 := sq_nonneg _
    nlinarith [hsum_sq]
  have hinv_ge : 2 / Real.sqrt (1 + x ^ 2) ≤ 1 / D1 q r + 1 / D2 q r := by
    have hsq_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have h1 : 2 / Real.sqrt (D1 q r * D2 q r) ≤ 1 / D1 q r + 1 / D2 q r := by
      have hp : 0 < Real.sqrt (D1 q r * D2 q r) := Real.sqrt_pos.mpr (mul_pos hD1_p hD2_p)
      rw [div_le_iff₀ hp]
      have hmul : (1 / D1 q r + 1 / D2 q r) * Real.sqrt (D1 q r * D2 q r) =
          (D1 q r + D2 q r) / Real.sqrt (D1 q r * D2 q r) := by
        have hsq : Real.sqrt (D1 q r * D2 q r) ^ 2 = D1 q r * D2 q r := Real.sq_sqrt (mul_pos hD1_p hD2_p).le
        field_simp [hD1_p.ne', hD2_p.ne', hp.ne']
        linear_combination (D1 q r + D2 q r) * hsq
      rw [hmul, le_div_iff₀ hp]
      have hsq2 : (2 * Real.sqrt (D1 q r * D2 q r)) ^ 2 ≤ (D1 q r + D2 q r) ^ 2 := by
        have : (2 * Real.sqrt (D1 q r * D2 q r)) ^ 2 = 4 * (Real.sqrt (D1 q r * D2 q r) ^ 2) := by ring
        rw [this, Real.sq_sqrt (mul_pos hD1_p hD2_p).le]
        nlinarith [sq_nonneg (D1 q r - D2 q r)]
      nlinarith
    have h2 : 2 / Real.sqrt (1 + x ^ 2) ≤ 2 / Real.sqrt (D1 q r * D2 q r) :=
      div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (mul_pos hD1_p hD2_p))
        (Real.sqrt_le_sqrt hprod_le)
    linarith
  have hsq_inv : 1 - x ^ 2 / 2 ≤ 1 / Real.sqrt (1 + x ^ 2) := by
    have hsq_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [le_div_iff₀ hsq_pos]
    have h1 : (1 - x ^ 2 / 2) ^ 2 * (1 + x ^ 2) ≤ 1 := by
      have : 1 - (1 - x ^ 2 / 2) ^ 2 * (1 + x ^ 2) = x ^ 4 * (3 - x ^ 2) / 4 := by ring
      have : 0 ≤ x ^ 4 * (3 - x ^ 2) / 4 := by
        have : 0 ≤ 3 - x ^ 2 := by nlinarith only [hx0, hx1]
        positivity
      linarith
    have h2 : ((1 - x ^ 2 / 2) * Real.sqrt (1 + x ^ 2)) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
    have hnn : 0 ≤ (1 - x ^ 2 / 2) * Real.sqrt (1 + x ^ 2) :=
      mul_nonneg (by nlinarith only [hx0, hx1]) hsq_pos.le
    nlinarith only [h2, hnn]
  have hpoly : 1 - x ≤ (1 - x ^ 2) * (1 - x ^ 2 / 2) := by
    have : (1 - x ^ 2) * (1 - x ^ 2 / 2) - (1 - x) = (1 - x) * x * (1 - x) * (2 + x) / 2 := by ring
    have : 0 ≤ (1 - x) * x * (1 - x) * (2 + x) / 2 := by
      have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
      positivity
    linarith
  have hgq_ge1 : (1 - x ^ 2) * (1 - x ^ 2 / 2) ≤ gq q r := by
    unfold gq
    have hnn : 0 ≤ (1 - x ^ 2) / 2 := by nlinarith only [hx0, hx1]
    have h1 : ((1 - x ^ 2) / 2) * (2 * (1 - x ^ 2 / 2)) ≤ ((1 - x ^ 2) / 2) * (1 / D1 q r + 1 / D2 q r) := by
      apply mul_le_mul_of_nonneg_left _ hnn
      have hrew : 2 * (1 / Real.sqrt (1 + x ^ 2)) = 2 / Real.sqrt (1 + x ^ 2) := by ring
      linarith
    have h2 : r ^ 4 = x ^ 2 := by dsimp only [x]; ring
    rw [h2]
    linarith
  linarith

private lemma half1_chk1 {q r : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) (hr0 : 0 < r) (hr1 : r < 1) :
    4 * (247 / 100 : ℝ) * (1 - r ^ 2) * (1 - q) *
        hTerm (D1 q r ^ 2) (4 * (247 / 100 : ℝ) * (1 - r ^ 2) ^ 2 * (1 - q)) (r ^ 2) +
      4 * (247 / 100 : ℝ) * (1 - r ^ 2) * q *
        hTerm (D2 q r ^ 2) (4 * (247 / 100 : ℝ) * (1 - r ^ 2) ^ 2 * q) (r ^ 2) +
      r ^ 2 * gq q r ≤
      4 * PAltDiv q r + gq q r := by
  set x := r ^ 2
  set t := Real.sqrt q
  have hx0 : 0 < x := sq_pos_of_pos hr0
  have hx1 : x < 1 := by dsimp only [x]; nlinarith only [hr0, hr1]
  have h1x : 0 < 1 - x := by linarith
  have hq1_lt : q < 1 := by linarith
  have ht0 : 0 < t := Real.sqrt_pos.mpr hq0
  have ht_sq : t ^ 2 = q := Real.sq_sqrt hq0.le
  have ht_le : t ≤ 5 / 7 := by nlinarith only [ht0, ht_sq, hq1]
  have hxq : x * q ≤ 1 / 2 := by nlinarith only [hx0, hx1, hq0, hq1]
  have hD1_p : 0 < D1 q r := D1_pos hq0 hr0.le hr1.le
  have hD2_p : 0 < D2 q r := D2_pos hq1_lt hr0.le hr1.le
  have hd1 := D1_sq (r := r) hq0.le
  have hd2 := D2_sq (r := r) hq1_lt.le
  have ⟨hS_gt1, _, _⟩ := SVal_bounds hq0 hq1_lt
  have hS_pos : 0 < SVal q := by linarith
  -- Upper bound on D1 + D2: D1 + D2 <= 2 + 2 * (S - 1) * x
  have hD1_le : D1 q r ≤ 1 - x + 2 * x * Real.sqrt q := by
    have hnn : 0 ≤ 1 - x + 2 * x * Real.sqrt q := by positivity
    have hsq : D1 q r ^ 2 ≤ (1 - x + 2 * x * Real.sqrt q) ^ 2 := by
      rw [hd1]
      change (1 - x) ^ 2 + 4 * x * q ≤ (1 - x + 2 * x * t) ^ 2
      have hdiff : (1 - x + 2 * x * t) ^ 2 - ((1 - x) ^ 2 + 4 * x * q) =
          4 * x * (1 - x) * t * (1 - t) := by rw [← ht_sq]; ring
      have hnn_d : 0 ≤ 4 * x * (1 - x) * t * (1 - t) := by
        have : 0 ≤ 1 - t := by linarith
        positivity
      linarith
    nlinarith only [hsq, hnn, hD1_p]
  have hD2_le : D2 q r ≤ 1 - x + 2 * x * Real.sqrt (1 - q) := by
    have hnn : 0 ≤ 1 - x + 2 * x * Real.sqrt (1 - q) := by positivity
    set s1 := Real.sqrt (1 - q)
    have hs1 : s1 ^ 2 = 1 - q := Real.sq_sqrt (sub_nonneg.mpr hq1_lt.le)
    have hs0 : 0 ≤ s1 := Real.sqrt_nonneg _
    have hs_le1 : s1 ≤ 1 := by nlinarith only [hs1, hs0, hq0]
    have hsq : D2 q r ^ 2 ≤ (1 - x + 2 * x * s1) ^ 2 := by
      rw [hd2]
      change (1 - x) ^ 2 + 4 * x * (1 - q) ≤ (1 - x + 2 * x * s1) ^ 2
      have hdiff : (1 - x + 2 * x * s1) ^ 2 - ((1 - x) ^ 2 + 4 * x * (1 - q)) =
          4 * x * (1 - x) * s1 * (1 - s1) := by rw [← hs1]; ring
      have hnn_d : 0 ≤ 4 * x * (1 - x) * s1 * (1 - s1) := by
        have : 0 ≤ 1 - s1 := sub_nonneg.mpr hs_le1
        positivity
      linarith
    nlinarith only [hsq, hnn, hD2_p]
  have hSub_ge : SVal q ≤ 1 + t - 1 / 2 * q := by
    unfold SVal
    have h1 : Real.sqrt (1 - q) ≤ 1 - 1 / 2 * q := by
      have hnn : 0 ≤ 1 - 1 / 2 * q := by linarith
      have hsq : 1 - q ≤ (1 - 1 / 2 * q) ^ 2 := by nlinarith only [hq0, hq1]
      rw [← Real.sqrt_sq hnn]; exact Real.sqrt_le_sqrt hsq
    dsimp only [t]; linarith
  set Sub := 1 + t - 1 / 2 * q
  set H2d := 2 + 2 * x - 3 / 4 * x * q
  set L1p := 1 - x + 2 * x * q + 3 / 2 * x ^ 2 * q * (1 - q)
  have hSub_pos : 0 < Sub := by dsimp only [Sub]; linarith [ht0, hq1]
  have hH2d_pos : 0 < H2d := by dsimp only [H2d]; linarith [hx0, hxq]
  have hPAlt_ge : 4 * (1 - x) + 4 * x / Sub ≤ 4 * PAltDiv q r := by
    unfold PAltDiv
    have hsum : D1 q r + D2 q r - 2 ≤ 2 * (SVal q - 1) * x := by
      unfold SVal; linarith [hD1_le, hD2_le]
    have h1 : 4 * (1 - (2 * (SVal q - 1) * x) / (2 * SVal q)) ≤ 4 * (1 - (D1 q r + D2 q r - 2) / (2 * SVal q)) := by
      have := div_le_div_of_nonneg_right hsum (by positivity : 0 ≤ 2 * SVal q)
      linarith
    have h2 : 4 * (1 - (2 * (SVal q - 1) * x) / (2 * SVal q)) = 4 * (1 - x) + 4 * x / SVal q := by
      field_simp [hS_pos.ne']; ring
    have h3 : 4 * x / Sub ≤ 4 * x / SVal q :=
      div_le_div_of_nonneg_left (by positivity) hS_pos hSub_ge
    linarith
  have hL1p_le : L1p ≤ D1 q r := by
    have hnn : 0 ≤ L1p := by
      dsimp only [L1p]
      have : 0 ≤ 1 - q := by linarith
      positivity
    have hsq : L1p ^ 2 ≤ D1 q r ^ 2 := by
      rw [hd1]
      change L1p ^ 2 ≤ (1 - x) ^ 2 + 4 * x * q
      have hdiff : ((1 - x) ^ 2 + 4 * x * q) - L1p ^ 2 =
          x ^ 2 * q * (1 - q) *
            (4 - 3 * (1 - x + 2 * x * q) - 9 / 4 * x ^ 2 * q * (1 - q)) := by
        dsimp only [L1p]; ring
      have hfac1 : 0 ≤ x ^ 2 * q * (1 - q) := by
        have : 0 ≤ 1 - q := by linarith
        positivity
      have hL1_le1 : 1 - x + 2 * x * q ≤ 1 := by
        have : 0 ≤ x * (1 - 2 * q) := mul_nonneg hx0.le (by linarith)
        linarith
      have hq1q : q * (1 - q) ≤ 1 / 4 := by nlinarith only [sq_nonneg (q - 1 / 2)]
      have hx2 : x ^ 2 ≤ 1 := by nlinarith only [hx0, hx1]
      have hprod_le : x ^ 2 * (q * (1 - q)) ≤ 1 * (1 / 4) :=
        mul_le_mul hx2 hq1q (mul_nonneg hq0.le (by linarith)) (by norm_num)
      have hfac2 : 0 ≤ 4 - 3 * (1 - x + 2 * x * q) - 9 / 4 * x ^ 2 * q * (1 - q) := by
        linarith [hL1_le1, hprod_le]
      have hnn_d := mul_nonneg hfac1 hfac2
      linarith
    nlinarith only [hsq, hnn, hD1_p]
  -- Invoke Bernstein certificates for M_num >= 0 and Q_num >= 0
  set u := (7 / 5 : ℝ) * t
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by dsimp only [u]; linarith
  have htu : (5 / 7 : ℝ) * u = t := by dsimp only [u]; ring
  set Mnum := ((5 - 6 * x + x ^ 2) * Sub + 4 * x) * H2d - 4 * (247 / 100 : ℝ) * q * Sub
  have hMnum_nn : 0 ≤ Mnum := by
    have h := chk1_M_nonneg x u hx0.le hx1.le hu0 hu1
    rw [htu, ht_sq] at h
    exact h
  have hQnum_nn : 0 ≤ x * Mnum ^ 2 + 2 * L1p * Mnum * (Sub * H2d) -
      4 * (247 / 100 : ℝ) * (1 - q) * (Sub * H2d) ^ 2 := by
    have h := chk1_Q_nonneg x u hx0.le hx1.le hu0 hu1
    rw [htu, ht_sq] at h
    exact h
  set M := Mnum / (Sub * H2d)
  have hM_nn : 0 ≤ M := div_nonneg hMnum_nn (by positivity)
  have hQ_M : 4 * (247 / 100 : ℝ) * (1 - q) ≤ x * M ^ 2 + 2 * D1 q r * M := by
    have h1 : 4 * (247 / 100 : ℝ) * (1 - q) ≤ x * M ^ 2 + 2 * L1p * M := by
      have hden_pos : 0 < (Sub * H2d) ^ 2 := by positivity
      have hdiv : (x * Mnum ^ 2 + 2 * L1p * Mnum * (Sub * H2d) -
          4 * (247 / 100 : ℝ) * (1 - q) * (Sub * H2d) ^ 2) / (Sub * H2d) ^ 2 =
          x * M ^ 2 + 2 * L1p * M - 4 * (247 / 100 : ℝ) * (1 - q) := by
        dsimp only [M]; field_simp [hSub_pos.ne', hH2d_pos.ne']
      have hnn := div_nonneg hQnum_nn hden_pos.le
      linarith
    have hmul := mul_le_mul_of_nonneg_right hL1p_le hM_nn
    linarith
  -- Deduce h1(x) <= M
  have hh1_le : 4 * (247 / 100 : ℝ) * (1 - x) * (1 - q) *
      hTerm (D1 q r ^ 2) (4 * (247 / 100 : ℝ) * (1 - x) ^ 2 * (1 - q)) x ≤ M := by
    have hden_eq : Real.sqrt ((1 - x) ^ 2 * D1 q r ^ 2 + x * (4 * (247 / 100 : ℝ) * (1 - x) ^ 2 * (1 - q))) +
        (1 - x) * Real.sqrt (D1 q r ^ 2) =
        (1 - x) * (Real.sqrt (D1 q r ^ 2 + 4 * (247 / 100 : ℝ) * x * (1 - q)) + D1 q r) := by
      have hfac : (1 - x) ^ 2 * D1 q r ^ 2 + x * (4 * (247 / 100 : ℝ) * (1 - x) ^ 2 * (1 - q)) =
          (1 - x) ^ 2 * (D1 q r ^ 2 + 4 * (247 / 100 : ℝ) * x * (1 - q)) := by ring
      rw [hfac, Real.sqrt_mul (sq_nonneg (1 - x)), Real.sqrt_sq h1x.le, Real.sqrt_sq hD1_p.le]
      ring
    unfold hTerm
    rw [hden_eq]
    have hsimp : 4 * (247 / 100 : ℝ) * (1 - x) * (1 - q) *
        (1 / ((1 - x) * (Real.sqrt (D1 q r ^ 2 + 4 * (247 / 100 : ℝ) * x * (1 - q)) + D1 q r))) =
        4 * (247 / 100 : ℝ) * (1 - q) / (Real.sqrt (D1 q r ^ 2 + 4 * (247 / 100 : ℝ) * x * (1 - q)) + D1 q r) := by
      field_simp [h1x.ne']
    rw [hsimp]
    have hden_pos : 0 < Real.sqrt (D1 q r ^ 2 + 4 * (247 / 100 : ℝ) * x * (1 - q)) + D1 q r := by positivity
    rw [div_le_iff₀ hden_pos]
    set C1 := 4 * (247 / 100 : ℝ) * (1 - q)
    have hC1_pos : 0 < C1 := by dsimp only [C1]; linarith
    by_cases hle : C1 ≤ M * D1 q r
    · have hnn_m := mul_nonneg hM_nn (Real.sqrt_nonneg (D1 q r ^ 2 + 4 * (247 / 100 : ℝ) * x * (1 - q)))
      linarith
    · push Not at hle
      have hsq : (C1 - M * D1 q r) ^ 2 ≤ (M * Real.sqrt (D1 q r ^ 2 + C1 * x)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ D1 q r ^ 2 + C1 * x)]
        have hdiff : M ^ 2 * (D1 q r ^ 2 + C1 * x) - (C1 - M * D1 q r) ^ 2 =
            C1 * (x * M ^ 2 + 2 * D1 q r * M - C1) := by ring
        have hnn : 0 ≤ C1 * (x * M ^ 2 + 2 * D1 q r * M - C1) :=
          mul_nonneg hC1_pos.le (sub_nonneg.mpr hQ_M)
        linarith
      have hsqrt_le : C1 - M * D1 q r ≤ M * Real.sqrt (D1 q r ^ 2 + C1 * x) := by
        have hnn : 0 ≤ M * Real.sqrt (D1 q r ^ 2 + C1 * x) := by positivity
        nlinarith only [hsq, hle, hnn]
      have heq_arg : D1 q r ^ 2 + 4 * (247 / 100 : ℝ) * x * (1 - q) = D1 q r ^ 2 + C1 * x := by
        dsimp only [C1]; ring
      rw [heq_arg]
      linarith
  have hh2 := h2_at_x_le hq0 hq1 hr0 hr1
  have hgq_ge := gq_ge_one_sub_sq hq0 hq1_lt hr0.le hr1.le
  have hM_id : M + 4 * (247 / 100 : ℝ) * q / H2d = 4 * (1 - x) + 4 * x / Sub + (1 - x) ^ 2 := by
    dsimp only [M, Mnum]; field_simp [hSub_pos.ne', hH2d_pos.ne']; ring
  have h1x_gq : (1 - x) ^ 2 ≤ (1 - x) * gq q r := by
    have : (1 - x) ^ 2 = (1 - x) * (1 - x) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hgq_ge h1x.le
  linarith [hh1_le, hh2, hM_id, hPAlt_ge, h1x_gq]

private noncomputable def Z1 (R q r : ℝ) : ℝ :=
  4 * r ^ 2 * R ^ 2 * (1 - r ^ 2) ^ 2 * (1 - q) / ((1 - r ^ 2 * R ^ 2) ^ 2 * D1 q r ^ 2)

private noncomputable def Z2 (R q r : ℝ) : ℝ :=
  4 * r ^ 2 * R ^ 2 * (1 - r ^ 2) ^ 2 * q / ((1 - r ^ 2 * R ^ 2) ^ 2 * D2 q r ^ 2)

private noncomputable def Y1 (R q r : ℝ) : ℝ :=
  4 * r ^ 6 * R ^ 2 * (1 - R ^ 2) ^ 2 * q / ((1 - r ^ 2 * R ^ 2) ^ 2 * D1 q r ^ 2)

private noncomputable def Y2 (R q r : ℝ) : ℝ :=
  4 * r ^ 6 * R ^ 2 * (1 - R ^ 2) ^ 2 * (1 - q) / ((1 - r ^ 2 * R ^ 2) ^ 2 * D2 q r ^ 2)

private noncomputable def L1True (R q : ℝ) : ℝ :=
  ((1 - R ^ 2) / R ^ 2) * ∫ r in (0 : ℝ)..1,
    (D1 q r * (gFn (Z1 R q r) - 1) + D2 q r * (gFn (Z2 R q r) - 1)) / (1 - r ^ 2 * R ^ 2) ^ 2

private lemma Z1_nonneg {R q r : ℝ} (hq1 : q ≤ 1) : 0 ≤ Z1 R q r := by
  unfold Z1; have : 0 ≤ 1 - q := sub_nonneg.mpr hq1; positivity

private lemma Z2_nonneg {R q r : ℝ} (hq0 : 0 ≤ q) : 0 ≤ Z2 R q r := by
  unfold Z2; positivity

private lemma Y1_nonneg {R q r : ℝ} (hq0 : 0 ≤ q) : 0 ≤ Y1 R q r := by
  unfold Y1; positivity

private lemma Y2_nonneg {R q r : ℝ} (hq1 : q ≤ 1) : 0 ≤ Y2 R q r := by
  unfold Y2; have : 0 ≤ 1 - q := sub_nonneg.mpr hq1; positivity

private lemma Z1_continuousOn {R q : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (hq0 : 0 < q) :
    ContinuousOn (Z1 R q) (Set.Icc 0 1) := by
  unfold Z1
  apply ContinuousOn.div
  · exact (by fun_prop : Continuous fun r : ℝ => 4 * r ^ 2 * R ^ 2 * (1 - r ^ 2) ^ 2 * (1 - q)).continuousOn
  · exact ((continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).pow 2).mul
      ((D1_continuousOn hq0).pow 2)
  · intro r hr
    have hω : 0 < 1 - r ^ 2 * R ^ 2 := one_sub_sq_mul_sq_pos hR0 hR1 hr.1 hr.2
    have hD1 : 0 < D1 q r := D1_pos hq0 hr.1 hr.2
    positivity

private lemma Z2_continuousOn {R q : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (hq1 : q < 1) :
    ContinuousOn (Z2 R q) (Set.Icc 0 1) := by
  unfold Z2
  apply ContinuousOn.div
  · exact (by fun_prop : Continuous fun r : ℝ => 4 * r ^ 2 * R ^ 2 * (1 - r ^ 2) ^ 2 * q).continuousOn
  · exact ((continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).pow 2).mul
      ((D2_continuousOn hq1).pow 2)
  · intro r hr
    have hω : 0 < 1 - r ^ 2 * R ^ 2 := one_sub_sq_mul_sq_pos hR0 hR1 hr.1 hr.2
    have hD2 : 0 < D2 q r := D2_pos hq1 hr.1 hr.2
    positivity

private lemma Y1_continuousOn {R q : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (hq0 : 0 < q) :
    ContinuousOn (Y1 R q) (Set.Icc 0 1) := by
  unfold Y1
  apply ContinuousOn.div
  · exact (by fun_prop : Continuous fun r : ℝ => 4 * r ^ 6 * R ^ 2 * (1 - R ^ 2) ^ 2 * q).continuousOn
  · exact ((continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).pow 2).mul
      ((D1_continuousOn hq0).pow 2)
  · intro r hr
    have hω : 0 < 1 - r ^ 2 * R ^ 2 := one_sub_sq_mul_sq_pos hR0 hR1 hr.1 hr.2
    have hD1 : 0 < D1 q r := D1_pos hq0 hr.1 hr.2
    positivity

private lemma Y2_continuousOn {R q : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (hq1 : q < 1) :
    ContinuousOn (Y2 R q) (Set.Icc 0 1) := by
  unfold Y2
  apply ContinuousOn.div
  · exact (by fun_prop : Continuous fun r : ℝ => 4 * r ^ 6 * R ^ 2 * (1 - R ^ 2) ^ 2 * (1 - q)).continuousOn
  · exact ((continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).pow 2).mul
      ((D2_continuousOn hq1).pow 2)
  · intro r hr
    have hω : 0 < 1 - r ^ 2 * R ^ 2 := one_sub_sq_mul_sq_pos hR0 hR1 hr.1 hr.2
    have hD2 : 0 < D2 q r := D2_pos hq1 hr.1 hr.2
    positivity

private lemma gpFn_measurable : Measurable gpFn := by
  unfold gpFn
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    ((((Real.continuous_arctan.comp Real.continuous_sqrt).measurable.div
        Real.continuous_sqrt.measurable).add
      (measurable_const.div (measurable_const.add measurable_id))).div_const 2)

private lemma gpFn_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ gpFn u := by
  unfold gpFn
  split_ifs with h0
  · norm_num
  · have hp : 0 < u := lt_of_le_of_ne hu (Ne.symm h0)
    have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr hp
    have hat : 0 ≤ Real.arctan (Real.sqrt u) := Real.arctan_nonneg.mpr hs.le
    positivity

private lemma half1_bound {R q : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) :
    L1True R q ≤ RHSVal R q := by
  have hq1_lt : q < 1 := by linarith
  have hω_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - r ^ 2 * R ^ 2 :=
    fun r hr => one_sub_sq_mul_sq_pos hR0.le hR1 hr.1 hr.2
  -- Pointwise bound comparing L1True integrand with second_ibp_ineq integrand
  have hpt : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ((1 - R ^ 2) / R ^ 2) *
          ((D1 q r * (gFn (Z1 R q r) - 1) + D2 q r * (gFn (Z2 R q r) - 1)) / (1 - r ^ 2 * R ^ 2) ^ 2) ≤
        (1 - R ^ 2) * ((r ^ 2 * (1 - r ^ 2) / (1 - r ^ 2 * R ^ 2) ^ 3) *
          (4 * PAltDiv q r + (1 - r ^ 2 * R ^ 2) * gq q r)) := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0; simp [Z1, Z2, gFn]
    by_cases hr1 : r = 1
    · subst hr1; simp [Z1, Z2, gFn]
    have hr0_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    have hr1_lt : r < 1 := lt_of_le_of_ne hr.2 hr1
    set x := r ^ 2
    set y := r ^ 2 * R ^ 2
    have hx0 : 0 < x := sq_pos_of_pos hr0_pos
    have hx1 : x < 1 := by dsimp only [x]; nlinarith only [hr0_pos, hr1_lt]
    have hy0 : 0 ≤ y := by positivity
    have hyx : y ≤ x := by dsimp only [x, y]; exact mul_le_of_le_one_right hx0.le (by nlinarith only [hR0, hR1])
    have hω : 0 < 1 - y := one_sub_sq_mul_sq_pos hR0.le hR1 hr.1 hr.2
    have hD1_p : 0 < D1 q r := D1_pos hq0 hr.1 hr.2
    have hD2_p : 0 < D2 q r := D2_pos hq1_lt hr.1 hr.2
    -- Bound D1 * (gFn Z1 - 1) and D2 * (gFn Z2 - 1) via one_add_mul_arctan_le_sqrt
    have hZ1_le : D1 q r * (gFn (Z1 R q r) - 1) / (1 - y) ^ 2 ≤
        R ^ 2 * (r ^ 2 * (1 - r ^ 2) / (1 - y) ^ 3) *
          (4 * (247 / 100 : ℝ) * (1 - x) * (1 - q) *
            hTerm (D1 q r ^ 2) (4 * (247 / 100 : ℝ) * (1 - x) ^ 2 * (1 - q)) y) := by
      have hZ1_nn : 0 ≤ Z1 R q r := Z1_nonneg hq1_lt.le
      have h1 := one_add_mul_arctan_le_sqrt (Real.sqrt_nonneg (Z1 R q r))
      rw [Real.sq_sqrt hZ1_nn] at h1
      have hg1 : gFn (Z1 R q r) - 1 ≤ Real.sqrt (1 + (247 / 100 : ℝ) * Z1 R q r) - 1 := by
        unfold gFn; linarith
      set B1 := 4 * (247 / 100 : ℝ) * (1 - x) ^ 2 * (1 - q)
      have hB1_0 : 0 ≤ B1 := by
        dsimp only [B1]
        have : 0 ≤ 1 - q := by linarith
        positivity
      have hrad : (1 - y) ^ 2 * D1 q r ^ 2 + y * B1 =
          ((1 - y) * D1 q r) ^ 2 * (1 + (247 / 100 : ℝ) * Z1 R q r) := by
        have hZ1_eq : Z1 R q r = 4 * y * (1 - x) ^ 2 * (1 - q) / ((1 - y) ^ 2 * D1 q r ^ 2) := by
          unfold Z1; dsimp only [x, y]; ring
        rw [hZ1_eq]
        set ω := 1 - y
        have hω_ne : ω ≠ 0 := hω.ne'
        field_simp [hω_ne, hD1_p.ne']
        dsimp only [B1]; ring
      have hmul_sq : (1 - y) * D1 q r * Real.sqrt (1 + (247 / 100 : ℝ) * Z1 R q r) =
          Real.sqrt ((1 - y) ^ 2 * D1 q r ^ 2 + y * B1) := by
        rw [hrad, Real.sqrt_mul (sq_nonneg ((1 - y) * D1 q r)), Real.sqrt_sq (mul_nonneg hω.le hD1_p.le)]
      have hrat : Real.sqrt ((1 - y) ^ 2 * D1 q r ^ 2 + y * B1) - (1 - y) * D1 q r =
          y * B1 * hTerm (D1 q r ^ 2) B1 y := by
        unfold hTerm
        rw [Real.sqrt_sq hD1_p.le]
        have hden_pos : 0 < Real.sqrt ((1 - y) ^ 2 * D1 q r ^ 2 + y * B1) + (1 - y) * D1 q r := by positivity
        rw [mul_one_div, eq_div_iff hden_pos.ne']
        have hsq_rad : Real.sqrt ((1 - y) ^ 2 * D1 q r ^ 2 + y * B1) ^ 2 =
            (1 - y) ^ 2 * D1 q r ^ 2 + y * B1 :=
          Real.sq_sqrt (by positivity)
        linear_combination hsq_rad
      have hstep : D1 q r * (Real.sqrt (1 + (247 / 100 : ℝ) * Z1 R q r) - 1) / (1 - y) ^ 2 =
          (Real.sqrt ((1 - y) ^ 2 * D1 q r ^ 2 + y * B1) - (1 - y) * D1 q r) / (1 - y) ^ 3 := by
        rw [← hmul_sq]; field_simp [hω.ne']
      have hstep2 : (y * B1 * hTerm (D1 q r ^ 2) B1 y) / (1 - y) ^ 3 =
          R ^ 2 * (r ^ 2 * (1 - r ^ 2) / (1 - y) ^ 3) *
            (4 * (247 / 100 : ℝ) * (1 - x) * (1 - q) * hTerm (D1 q r ^ 2) B1 y) := by
        dsimp only [B1, x, y]; ring
      calc D1 q r * (gFn (Z1 R q r) - 1) / (1 - y) ^ 2
          ≤ D1 q r * (Real.sqrt (1 + (247 / 100 : ℝ) * Z1 R q r) - 1) / (1 - y) ^ 2 := by
            apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg1 hD1_p.le) (sq_nonneg _)
        _ = y * B1 * hTerm (D1 q r ^ 2) B1 y / (1 - y) ^ 3 := by rw [hstep, hrat]
        _ = _ := hstep2
    have hZ2_le : D2 q r * (gFn (Z2 R q r) - 1) / (1 - y) ^ 2 ≤
        R ^ 2 * (r ^ 2 * (1 - r ^ 2) / (1 - y) ^ 3) *
          (4 * (247 / 100 : ℝ) * (1 - x) * q *
            hTerm (D2 q r ^ 2) (4 * (247 / 100 : ℝ) * (1 - x) ^ 2 * q) y) := by
      have hZ2_nn : 0 ≤ Z2 R q r := Z2_nonneg hq0.le
      have h1 := one_add_mul_arctan_le_sqrt (Real.sqrt_nonneg (Z2 R q r))
      rw [Real.sq_sqrt hZ2_nn] at h1
      have hg2 : gFn (Z2 R q r) - 1 ≤ Real.sqrt (1 + (247 / 100 : ℝ) * Z2 R q r) - 1 := by
        unfold gFn; linarith
      set B2 := 4 * (247 / 100 : ℝ) * (1 - x) ^ 2 * q
      have hB2_0 : 0 ≤ B2 := by dsimp only [B2]; positivity
      have hrad : (1 - y) ^ 2 * D2 q r ^ 2 + y * B2 =
          ((1 - y) * D2 q r) ^ 2 * (1 + (247 / 100 : ℝ) * Z2 R q r) := by
        have hZ2_eq : Z2 R q r = 4 * y * (1 - x) ^ 2 * q / ((1 - y) ^ 2 * D2 q r ^ 2) := by
          unfold Z2; dsimp only [x, y]; ring
        rw [hZ2_eq]
        set ω := 1 - y
        have hω_ne : ω ≠ 0 := hω.ne'
        field_simp [hω_ne, hD2_p.ne']
        dsimp only [B2]; ring
      have hmul_sq : (1 - y) * D2 q r * Real.sqrt (1 + (247 / 100 : ℝ) * Z2 R q r) =
          Real.sqrt ((1 - y) ^ 2 * D2 q r ^ 2 + y * B2) := by
        rw [hrad, Real.sqrt_mul (sq_nonneg ((1 - y) * D2 q r)), Real.sqrt_sq (mul_nonneg hω.le hD2_p.le)]
      have hrat : Real.sqrt ((1 - y) ^ 2 * D2 q r ^ 2 + y * B2) - (1 - y) * D2 q r =
          y * B2 * hTerm (D2 q r ^ 2) B2 y := by
        unfold hTerm
        rw [Real.sqrt_sq hD2_p.le]
        have hden_pos : 0 < Real.sqrt ((1 - y) ^ 2 * D2 q r ^ 2 + y * B2) + (1 - y) * D2 q r := by positivity
        rw [mul_one_div, eq_div_iff hden_pos.ne']
        have hsq_rad : Real.sqrt ((1 - y) ^ 2 * D2 q r ^ 2 + y * B2) ^ 2 =
            (1 - y) ^ 2 * D2 q r ^ 2 + y * B2 :=
          Real.sq_sqrt (by positivity)
        linear_combination hsq_rad
      have hstep : D2 q r * (Real.sqrt (1 + (247 / 100 : ℝ) * Z2 R q r) - 1) / (1 - y) ^ 2 =
          (Real.sqrt ((1 - y) ^ 2 * D2 q r ^ 2 + y * B2) - (1 - y) * D2 q r) / (1 - y) ^ 3 := by
        rw [← hmul_sq]; field_simp [hω.ne']
      have hstep2 : (y * B2 * hTerm (D2 q r ^ 2) B2 y) / (1 - y) ^ 3 =
          R ^ 2 * (r ^ 2 * (1 - r ^ 2) / (1 - y) ^ 3) *
            (4 * (247 / 100 : ℝ) * (1 - x) * q * hTerm (D2 q r ^ 2) B2 y) := by
        dsimp only [B2, x, y]; ring
      calc D2 q r * (gFn (Z2 R q r) - 1) / (1 - y) ^ 2
          ≤ D2 q r * (Real.sqrt (1 + (247 / 100 : ℝ) * Z2 R q r) - 1) / (1 - y) ^ 2 := by
            apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg2 hD2_p.le) (sq_nonneg _)
        _ = y * B2 * hTerm (D2 q r ^ 2) B2 y / (1 - y) ^ 3 := by rw [hstep, hrat]
        _ = _ := hstep2
    -- Eliminate y via convexity/monotonicity of hTerm
    set B1 := 4 * (247 / 100 : ℝ) * (1 - x) ^ 2 * (1 - q)
    set B2 := 4 * (247 / 100 : ℝ) * (1 - x) ^ 2 * q
    set c1 := 4 * (247 / 100 : ℝ) * (1 - x) * (1 - q)
    set c2 := 4 * (247 / 100 : ℝ) * (1 - x) * q
    have hc1_nn : 0 ≤ c1 := by
      dsimp only [c1]
      have : 0 ≤ 1 - x := by linarith
      have : 0 ≤ 1 - q := by linarith
      positivity
    have hc2_nn : 0 ≤ c2 := by
      dsimp only [c2]
      have : 0 ≤ 1 - x := by linarith
      positivity
    have hB1_nn : 0 ≤ B1 := by
      dsimp only [B1]
      have : 0 ≤ 1 - q := by linarith
      positivity
    have hB2_nn : 0 ≤ B2 := by dsimp only [B2]; positivity
    have hgq_nn : 0 ≤ gq q r := by
      unfold gq; have : 0 ≤ 1 - r ^ 4 := one_sub_pow_four_nonneg hr.1 hr.2; positivity
    have hchk0 : c1 * hTerm (D1 q r ^ 2) B1 0 + c2 * hTerm (D2 q r ^ 2) B2 0 ≤
        4 * PAltDiv q r + gq q r := half1_chk0 hq0 hq1 hr0_pos hr1_lt
    have hchk1 : c1 * hTerm (D1 q r ^ 2) B1 x + c2 * hTerm (D2 q r ^ 2) B2 x + x * gq q r ≤
        4 * PAltDiv q r + gq q r := half1_chk1 hq0 hq1 hr0_pos hr1_lt
    have hchk2 : c1 * hTerm (D1 q r ^ 2) B1 0 + c2 * hTerm (D2 q r ^ 2) B2 x ≤
        4 * PAltDiv q r + gq q r := half1_chk2 hq0 hq1 hr0_pos hr1_lt
    have hphi_le : c1 * hTerm (D1 q r ^ 2) B1 y + c2 * hTerm (D2 q r ^ 2) B2 y + y * gq q r ≤
        4 * PAltDiv q r + gq q r := by
      have hD1_le_D2 : D1 q r ^ 2 ≤ D2 q r ^ 2 := by
        rw [D1_sq hq0.le, D2_sq hq1_lt.le]
        have : 4 * r ^ 2 * q ≤ 4 * r ^ 2 * (1 - q) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      by_cases h1 : B1 ≤ 4 * D1 q r ^ 2
      · have h2 : B2 ≤ 4 * D2 q r ^ 2 := by
          have hB2_le_B1 : B2 ≤ B1 := by
            dsimp only [B1, B2]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        have hm1 := hTerm_mono_of_le (sq_pos_of_pos hD1_p) hB1_nn h1 hy0 hyx hx1
        have hm2 := hTerm_mono_of_le (sq_pos_of_pos hD2_p) hB2_nn h2 hy0 hyx hx1
        have hgy : y * gq q r ≤ x * gq q r := mul_le_mul_of_nonneg_right hyx hgq_nn
        have hm1' := mul_le_mul_of_nonneg_left hm1 hc1_nn
        have hm2' := mul_le_mul_of_nonneg_left hm2 hc2_nn
        linarith [hchk1, hm1', hm2', hgy]
      · push Not at h1
        have hcv1 := hTerm_convex_of_ge (sq_pos_of_pos hD1_p) h1.le hy0 hyx hx0 hx1
        set lam := y / x
        have hlam0 : 0 ≤ lam := div_nonneg hy0 hx0.le
        have hlam1 : lam ≤ 1 := (div_le_one hx0).mpr hyx
        have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
        have hylam : y = lam * x := (div_mul_cancel₀ y hx0.ne').symm
        by_cases h2 : B2 ≤ 4 * D2 q r ^ 2
        · have hm2 := hTerm_mono_of_le (sq_pos_of_pos hD2_p) hB2_nn h2 hy0 hyx hx1
          have hstep : c1 * hTerm (D1 q r ^ 2) B1 y + c2 * hTerm (D2 q r ^ 2) B2 y + y * gq q r ≤
              (1 - lam) * (c1 * hTerm (D1 q r ^ 2) B1 0 + c2 * hTerm (D2 q r ^ 2) B2 x) +
              lam * (c1 * hTerm (D1 q r ^ 2) B1 x + c2 * hTerm (D2 q r ^ 2) B2 x + x * gq q r) := by
            have hcv1' := mul_le_mul_of_nonneg_left hcv1 hc1_nn
            have hm2' := mul_le_mul_of_nonneg_left hm2 hc2_nn
            have : y * gq q r = lam * (x * gq q r) := by rw [hylam]; ring
            linarith
          have hb1 := mul_le_mul_of_nonneg_left hchk2 h1lam
          have hb2 := mul_le_mul_of_nonneg_left hchk1 hlam0
          linarith
        · push Not at h2
          have hcv2 := hTerm_convex_of_ge (sq_pos_of_pos hD2_p) h2.le hy0 hyx hx0 hx1
          have hstep : c1 * hTerm (D1 q r ^ 2) B1 y + c2 * hTerm (D2 q r ^ 2) B2 y + y * gq q r ≤
              (1 - lam) * (c1 * hTerm (D1 q r ^ 2) B1 0 + c2 * hTerm (D2 q r ^ 2) B2 0) +
              lam * (c1 * hTerm (D1 q r ^ 2) B1 x + c2 * hTerm (D2 q r ^ 2) B2 x + x * gq q r) := by
            have hcv1' := mul_le_mul_of_nonneg_left hcv1 hc1_nn
            have hcv2' := mul_le_mul_of_nonneg_left hcv2 hc2_nn
            have : y * gq q r = lam * (x * gq q r) := by rw [hylam]; ring
            linarith
          have hb1 := mul_le_mul_of_nonneg_left hchk0 h1lam
          have hb2 := mul_le_mul_of_nonneg_left hchk1 hlam0
          linarith
    have hsum_Z : (D1 q r * (gFn (Z1 R q r) - 1) + D2 q r * (gFn (Z2 R q r) - 1)) / (1 - y) ^ 2 ≤
        R ^ 2 * (r ^ 2 * (1 - r ^ 2) / (1 - y) ^ 3) * (4 * PAltDiv q r + (1 - y) * gq q r) := by
      have hadd := add_le_add hZ1_le hZ2_le
      have hfactor : 0 ≤ R ^ 2 * (r ^ 2 * (1 - r ^ 2) / (1 - y) ^ 3) := by
        have : 0 ≤ 1 - r ^ 2 := by change 0 ≤ 1 - x; linarith
        positivity
      have hstep : c1 * hTerm (D1 q r ^ 2) B1 y + c2 * hTerm (D2 q r ^ 2) B2 y ≤
          4 * PAltDiv q r + (1 - y) * gq q r := by linarith [hphi_le]
      have h1 : (D1 q r * (gFn (Z1 R q r) - 1) + D2 q r * (gFn (Z2 R q r) - 1)) / (1 - y) ^ 2 =
          D1 q r * (gFn (Z1 R q r) - 1) / (1 - y) ^ 2 + D2 q r * (gFn (Z2 R q r) - 1) / (1 - y) ^ 2 := by ring
      rw [h1]
      calc D1 q r * (gFn (Z1 R q r) - 1) / (1 - y) ^ 2 + D2 q r * (gFn (Z2 R q r) - 1) / (1 - y) ^ 2
          ≤ R ^ 2 * (r ^ 2 * (1 - r ^ 2) / (1 - y) ^ 3) *
              (c1 * hTerm (D1 q r ^ 2) B1 y + c2 * hTerm (D2 q r ^ 2) B2 y) := by linarith
        _ ≤ R ^ 2 * (r ^ 2 * (1 - r ^ 2) / (1 - y) ^ 3) * (4 * PAltDiv q r + (1 - y) * gq q r) :=
            mul_le_mul_of_nonneg_left hstep hfactor
    have hcoeff_nn : 0 ≤ (1 - R ^ 2) / R ^ 2 := div_nonneg (by nlinarith only [hR0, hR1]) (sq_nonneg R)
    have hmul := mul_le_mul_of_nonneg_left hsum_Z hcoeff_nn
    have hcancel : (1 - R ^ 2) / R ^ 2 *
        (R ^ 2 * (r ^ 2 * (1 - r ^ 2) / (1 - y) ^ 3) * (4 * PAltDiv q r + (1 - y) * gq q r)) =
        (1 - R ^ 2) * ((r ^ 2 * (1 - r ^ 2) / (1 - y) ^ 3) * (4 * PAltDiv q r + (1 - y) * gq q r)) := by
      field_simp [hR0.ne']
    linarith
  have hi_lhs : IntervalIntegrable
      (fun r => (D1 q r * (gFn (Z1 R q r) - 1) + D2 q r * (gFn (Z2 R q r) - 1)) / (1 - r ^ 2 * R ^ 2) ^ 2)
      volume 0 1 := by
    have hc1 : ContinuousOn (fun r => gFn (Z1 R q r)) (Set.Icc 0 1) :=
      gFn_continuousOn.comp (Z1_continuousOn hR0.le hR1 hq0) (fun r _ => Z1_nonneg hq1_lt.le)
    have hc2 : ContinuousOn (fun r => gFn (Z2 R q r)) (Set.Icc 0 1) :=
      gFn_continuousOn.comp (Z2_continuousOn hR0.le hR1 hq1_lt) (fun r _ => Z2_nonneg hq0.le)
    have hc : ContinuousOn
        (fun r => (D1 q r * (gFn (Z1 R q r) - 1) + D2 q r * (gFn (Z2 R q r) - 1)) / (1 - r ^ 2 * R ^ 2) ^ 2)
        (Set.Icc 0 1) := by
      apply ContinuousOn.div
      · exact ((D1_continuousOn hq0).mul (hc1.sub continuousOn_const)).add
          ((D2_continuousOn hq1_lt).mul (hc2.sub continuousOn_const))
      · exact (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).pow 2
      · intro r hr; exact (sq_pos_of_pos (hω_pos r hr)).ne'
    exact hc.intervalIntegrable_of_Icc (by norm_num)
  have hi_rhs : IntervalIntegrable
      (fun r => (r ^ 2 * (1 - r ^ 2) / (1 - r ^ 2 * R ^ 2) ^ 3) *
        (4 * PAltDiv q r + (1 - r ^ 2 * R ^ 2) * gq q r)) volume 0 1 := by
    have hPAltDiv : ContinuousOn (PAltDiv q) (Set.Icc 0 1) := by
      unfold PAltDiv
      exact continuousOn_const.sub (((D1_continuousOn hq0).add (D2_continuousOn hq1_lt) |>.sub continuousOn_const).div_const _)
    have hc : ContinuousOn
        (fun r => (r ^ 2 * (1 - r ^ 2) / (1 - r ^ 2 * R ^ 2) ^ 3) *
          (4 * PAltDiv q r + (1 - r ^ 2 * R ^ 2) * gq q r)) (Set.Icc 0 1) := by
      apply ContinuousOn.mul
      · apply ContinuousOn.div
        · exact (continuousOn_pow 2).mul (continuousOn_const.sub (continuousOn_pow 2))
        · exact (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).pow 3
        · intro r hr; exact (pow_pos (hω_pos r hr) 3).ne'
      · exact (continuousOn_const.mul hPAltDiv).add
          ((continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).mul (gq_continuousOn hq0 hq1_lt))
    exact hc.intervalIntegrable_of_Icc (by norm_num)
  have hint_le : L1True R q ≤ (1 - R ^ 2) * ∫ r in (0 : ℝ)..1,
      (r ^ 2 * (1 - r ^ 2) / (1 - r ^ 2 * R ^ 2) ^ 3) *
        (4 * PAltDiv q r + (1 - r ^ 2 * R ^ 2) * gq q r) := by
    unfold L1True
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by norm_num)
      (hi_lhs.const_mul _) (hi_rhs.const_mul _) hpt
  exact le_trans hint_le (second_ibp_ineq hR0.le hR1 hq0 hq1)

/-! ### Section 7: Half 2 (p = 0 tangent bound) -/

private lemma pA_bound {R q : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) :
    ((1 - R ^ 2) / R ^ 2) * ∫ r in (0 : ℝ)..1,
        (D1 q r * (Y1 R q r * gpFn (Z1 R q r)) + D2 q r * (Y2 R q r * gpFn (Z2 R q r))) /
          (1 - r ^ 2 * R ^ 2) ^ 2 ≤ SVal q / 3 := by
  have hq1_lt : q < 1 := by linarith
  have hω_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - r ^ 2 * R ^ 2 :=
    fun r hr => one_sub_sq_mul_sq_pos hR0.le hR1 hr.1 hr.2
  let w : ℝ → ℝ := fun r => q / D1 q r + (1 - q) / D2 q r
  have hw_cont : ContinuousOn w (Set.Icc 0 1) := by
    dsimp only [w]
    exact (continuousOn_const.div (D1_continuousOn hq0) (fun r hr => (D1_pos hq0 hr.1 hr.2).ne')).add
      (continuousOn_const.div (D2_continuousOn hq1_lt) (fun r hr => (D2_pos hq1_lt hr.1 hr.2).ne'))
  -- Step 1: Bound integrand using gpFn <= 1
  have hpt1 : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ((1 - R ^ 2) / R ^ 2) *
          ((D1 q r * (Y1 R q r * gpFn (Z1 R q r)) + D2 q r * (Y2 R q r * gpFn (Z2 R q r))) /
            (1 - r ^ 2 * R ^ 2) ^ 2) ≤
        4 * (1 - R ^ 2) ^ 3 * (r ^ 6 * w r / (1 - r ^ 2 * R ^ 2) ^ 4) := by
    intro r hr
    have hω := hω_pos r hr
    have hD1 := D1_pos hq0 hr.1 hr.2
    have hD2 := D2_pos hq1_lt hr.1 hr.2
    have hg1 : gpFn (Z1 R q r) ≤ 1 := gpFn_le_one (Z1_nonneg hq1_lt.le)
    have hg2 : gpFn (Z2 R q r) ≤ 1 := gpFn_le_one (Z2_nonneg hq0.le)
    have hY1_nn : 0 ≤ Y1 R q r := Y1_nonneg hq0.le
    have hY2_nn : 0 ≤ Y2 R q r := Y2_nonneg hq1_lt.le
    have hle : D1 q r * (Y1 R q r * gpFn (Z1 R q r)) + D2 q r * (Y2 R q r * gpFn (Z2 R q r)) ≤
        D1 q r * Y1 R q r + D2 q r * Y2 R q r := by
      have h1 : D1 q r * (Y1 R q r * gpFn (Z1 R q r)) ≤ D1 q r * (Y1 R q r * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg1 hY1_nn) hD1.le
      have h2 : D2 q r * (Y2 R q r * gpFn (Z2 R q r)) ≤ D2 q r * (Y2 R q r * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg2 hY2_nn) hD2.le
      linarith
    have heq : ((1 - R ^ 2) / R ^ 2) * ((D1 q r * Y1 R q r + D2 q r * Y2 R q r) / (1 - r ^ 2 * R ^ 2) ^ 2) =
        4 * (1 - R ^ 2) ^ 3 * (r ^ 6 * w r / (1 - r ^ 2 * R ^ 2) ^ 4) := by
      unfold Y1 Y2; dsimp only [w]
      set ω := 1 - r ^ 2 * R ^ 2
      have hω_ne : ω ≠ 0 := hω.ne'
      field_simp [hR0.ne', hω_ne, hD1.ne', hD2.ne']
    have hcoeff : 0 ≤ (1 - R ^ 2) / R ^ 2 := div_nonneg (by nlinarith only [hR0, hR1]) (sq_nonneg R)
    rw [← heq]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle (sq_nonneg _)) hcoeff
  -- Step 2: Integrate W'(r) where W(r) = r^7 * w(r) / (1 - r^2 R^2)^3
  let W : ℝ → ℝ := fun r => r ^ 7 * w r / (1 - r ^ 2 * R ^ 2) ^ 3
  let W' : ℝ → ℝ := fun r =>
    6 * (r ^ 6 * w r / (1 - r ^ 2 * R ^ 2) ^ 4) +
    r ^ 6 * (1 - r ^ 4) * (q / D1 q r ^ 3 + (1 - q) / D2 q r ^ 3) / (1 - r ^ 2 * R ^ 2) ^ 3
  have hW_deriv : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt W (W' r) r := by
    intro r hr
    rw [Set.uIcc_of_le (by norm_num)] at hr
    have hω := hω_pos r hr
    have hD1 := D1_pos hq0 hr.1 hr.2
    have hD2 := D2_pos hq1_lt hr.1 hr.2
    have hd1 := hasDerivAt_D1 hq0 hr.1 hr.2
    have hd2 := hasDerivAt_D2 hq1_lt hr.1 hr.2
    have hrD1_d : HasDerivAt (fun t => t / D1 q t) ((1 - r ^ 4) / D1 q r ^ 3) r :=
      hasDerivAt_congr ((hasDerivAt_id r).div hd1 hD1.ne') (by
        have hsq := D1_sq (r := r) hq0.le
        simp only [id_eq]
        field_simp [hD1.ne']
        linear_combination hsq)
    have hrD2_d : HasDerivAt (fun t => t / D2 q t) ((1 - r ^ 4) / D2 q r ^ 3) r :=
      hasDerivAt_congr ((hasDerivAt_id r).div hd2 hD2.ne') (by
        have hsq := D2_sq (r := r) hq1_lt.le
        simp only [id_eq]
        field_simp [hD2.ne']
        linear_combination hsq)
    have hrw_d : HasDerivAt (fun t => t * w t)
        ((1 - r ^ 4) * (q / D1 q r ^ 3 + (1 - q) / D2 q r ^ 3)) r := by
      have hfun : (fun t => t * w t) = fun t => q * (t / D1 q t) + (1 - q) * (t / D2 q t) := by
        funext t; dsimp only [w]; ring
      rw [hfun]
      exact hasDerivAt_congr ((hrD1_d.const_mul q).add (hrD2_d.const_mul (1 - q))) (by ring)
    have hnum_d : HasDerivAt (fun t => t ^ 7 * w t)
        (6 * r ^ 5 * (r * w r) + r ^ 6 * ((1 - r ^ 4) * (q / D1 q r ^ 3 + (1 - q) / D2 q r ^ 3))) r := by
      have hfun : (fun t => t ^ 7 * w t) = fun t => t ^ 6 * (t * w t) := by funext t; ring
      rw [hfun]
      exact hasDerivAt_congr ((hasDerivAt_pow 6 r).mul hrw_d) (by ring)
    have hden_d : HasDerivAt (fun t => (1 - t ^ 2 * R ^ 2) ^ 3)
        (-6 * r * R ^ 2 * (1 - r ^ 2 * R ^ 2) ^ 2) r := by
      have h1 : HasDerivAt (fun t => 1 - t ^ 2 * R ^ 2) (-2 * r * R ^ 2) r :=
        hasDerivAt_congr ((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_pow 2 r).mul_const (R ^ 2))) (by ring)
      exact hasDerivAt_congr (h1.pow 3) (by ring)
    have hq_d : HasDerivAt W _ r := hnum_d.div hden_d (pow_pos hω 3).ne'
    exact hasDerivAt_congr hq_d (by
      dsimp only [W']
      field_simp [hω.ne']
      ring)
  have hcont_r6 : ContinuousOn (fun r => r ^ 6 * w r / (1 - r ^ 2 * R ^ 2) ^ 4) (Set.Icc 0 1) := by
    apply ContinuousOn.div
    · exact (continuousOn_pow 6).mul hw_cont
    · exact (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).pow 4
    · intro r hr; exact (pow_pos (hω_pos r hr) 4).ne'
  have hcont_rem : ContinuousOn
      (fun r => r ^ 6 * (1 - r ^ 4) * (q / D1 q r ^ 3 + (1 - q) / D2 q r ^ 3) / (1 - r ^ 2 * R ^ 2) ^ 3)
      (Set.Icc 0 1) := by
    apply ContinuousOn.div
    · apply ContinuousOn.mul
      · exact (continuousOn_pow 6).mul (continuousOn_const.sub (continuousOn_pow 4))
      · exact (continuousOn_const.div ((D1_continuousOn hq0).pow 3) (fun r hr => (pow_pos (D1_pos hq0 hr.1 hr.2) 3).ne')).add
          (continuousOn_const.div ((D2_continuousOn hq1_lt).pow 3) (fun r hr => (pow_pos (D2_pos hq1_lt hr.1 hr.2) 3).ne'))
    · exact (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).pow 3
    · intro r hr; exact (pow_pos (hω_pos r hr) 3).ne'
  have hi_r6 : IntervalIntegrable (fun r => r ^ 6 * w r / (1 - r ^ 2 * R ^ 2) ^ 4) volume 0 1 :=
    hcont_r6.intervalIntegrable_of_Icc (by norm_num)
  have hi_W' : IntervalIntegrable W' volume 0 1 :=
    (hi_r6.const_mul 6).add (hcont_rem.intervalIntegrable_of_Icc (by norm_num))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hW_deriv hi_W'
  have hW0 : W 0 = 0 := by simp [W]
  have hW1 : W 1 = (SVal q / 2) / (1 - R ^ 2) ^ 3 := by
    dsimp only [W, w]
    have hD1_1 : D1 q 1 = 2 * Real.sqrt q := by
      unfold D1; simp only [one_pow, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_add, mul_one]
      rw [show (4 : ℝ) * q = 2 ^ 2 * q by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hD2_1 : D2 q 1 = 2 * Real.sqrt (1 - q) := by
      unfold D2; simp only [one_pow, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_add, mul_one]
      rw [show (4 : ℝ) * (1 - q) = 2 ^ 2 * (1 - q) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [hD1_1, hD2_1]
    have h1 : q / (2 * Real.sqrt q) = Real.sqrt q / 2 := by
      have hs := Real.sq_sqrt hq0.le
      field_simp [(Real.sqrt_pos.mpr hq0).ne']; linarith
    have h2 : (1 - q) / (2 * Real.sqrt (1 - q)) = Real.sqrt (1 - q) / 2 := by
      have hs := Real.sq_sqrt (sub_nonneg.mpr hq1_lt.le)
      field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < 1 - q)).ne']; linarith
    rw [h1, h2]
    unfold SVal
    simp only [one_pow, one_mul]
    ring
  have h6le : ∫ r in (0 : ℝ)..1, 6 * (r ^ 6 * w r / (1 - r ^ 2 * R ^ 2) ^ 4) ≤ ∫ r in (0 : ℝ)..1, W' r := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hi_r6.const_mul 6) hi_W'
    intro r hr
    dsimp only [W']
    have hrem_nn : 0 ≤ r ^ 6 * (1 - r ^ 4) * (q / D1 q r ^ 3 + (1 - q) / D2 q r ^ 3) / (1 - r ^ 2 * R ^ 2) ^ 3 := by
      have h1r4 : 0 ≤ 1 - r ^ 4 := one_sub_pow_four_nonneg hr.1 hr.2
      have hD1 := D1_pos hq0 hr.1 hr.2
      have hD2 := D2_pos hq1_lt hr.1 hr.2
      have hω := hω_pos r hr
      have h1q : 0 ≤ 1 - q := by linarith
      positivity
    linarith
  rw [hftc, hW1, hW0, sub_zero, intervalIntegral.integral_const_mul] at h6le
  -- Integrability of LHS integrand (continuous on [0, 1] except possibly at r = 0, 1 where Z1 = Z2 = 0!)
  have hi_lhs : IntervalIntegrable
      (fun r => (D1 q r * (Y1 R q r * gpFn (Z1 R q r)) + D2 q r * (Y2 R q r * gpFn (Z2 R q r))) /
        (1 - r ^ 2 * R ^ 2) ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have hcont_dom : ContinuousOn (fun r => 4 * R ^ 2 * (1 - R ^ 2) ^ 2 * (r ^ 6 * w r / (1 - r ^ 2 * R ^ 2) ^ 4)) (Set.Icc 0 1) :=
      continuousOn_const.mul hcont_r6
    apply Integrable.mono' (hcont_dom.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    · have hmZ1 : AEStronglyMeasurable (fun r => gpFn (Z1 R q r)) (volume.restrict (Set.Ioc 0 1)) :=
        (gpFn_measurable.comp_aemeasurable (((Z1_continuousOn hR0.le hR1 hq0).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc).aemeasurable).aestronglyMeasurable
      have hmZ2 : AEStronglyMeasurable (fun r => gpFn (Z2 R q r)) (volume.restrict (Set.Ioc 0 1)) :=
        (gpFn_measurable.comp_aemeasurable (((Z2_continuousOn hR0.le hR1 hq1_lt).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc).aemeasurable).aestronglyMeasurable
      have hmD1 := ((D1_continuousOn hq0).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmD2 := ((D2_continuousOn hq1_lt).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmY1 := ((Y1_continuousOn hR0.le hR1 hq0).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmY2 := ((Y2_continuousOn hR0.le hR1 hq1_lt).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmDen : AEStronglyMeasurable (fun r : ℝ => (1 - r ^ 2 * R ^ 2) ^ 2) (volume.restrict (Set.Ioc 0 1)) :=
        (by fun_prop : Continuous fun r : ℝ => (1 - r ^ 2 * R ^ 2) ^ 2).aestronglyMeasurable
      exact (((hmD1.mul (hmY1.mul hmZ1)).add (hmD2.mul (hmY2.mul hmZ2))).aemeasurable.div hmDen.aemeasurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hr
      have hω := hω_pos r hr'
      have hD1 := D1_pos hq0 hr'.1 hr'.2
      have hD2 := D2_pos hq1_lt hr'.1 hr'.2
      have hgp1_nn : 0 ≤ gpFn (Z1 R q r) := gpFn_nonneg (Z1_nonneg hq1_lt.le)
      have hgp2_nn : 0 ≤ gpFn (Z2 R q r) := gpFn_nonneg (Z2_nonneg hq0.le)
      have hnn : 0 ≤ (D1 q r * (Y1 R q r * gpFn (Z1 R q r)) + D2 q r * (Y2 R q r * gpFn (Z2 R q r))) /
          (1 - r ^ 2 * R ^ 2) ^ 2 := by
        have := Y1_nonneg (R := R) (r := r) hq0.le
        have := Y2_nonneg (R := R) (r := r) hq1_lt.le
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hpt_r := hpt1 r hr'
      have h1R2 : 0 < 1 - R ^ 2 := by nlinarith only [hR0, hR1]
      have hmul := mul_le_mul_of_nonneg_left hpt_r (show 0 ≤ R ^ 2 / (1 - R ^ 2) by positivity)
      have hsimpL : R ^ 2 / (1 - R ^ 2) * (((1 - R ^ 2) / R ^ 2) *
          ((D1 q r * (Y1 R q r * gpFn (Z1 R q r)) + D2 q r * (Y2 R q r * gpFn (Z2 R q r))) /
            (1 - r ^ 2 * R ^ 2) ^ 2)) =
          (D1 q r * (Y1 R q r * gpFn (Z1 R q r)) + D2 q r * (Y2 R q r * gpFn (Z2 R q r))) /
            (1 - r ^ 2 * R ^ 2) ^ 2 := by field_simp [hR0.ne', h1R2.ne']
      have hsimpR : R ^ 2 / (1 - R ^ 2) * (4 * (1 - R ^ 2) ^ 3 * (r ^ 6 * w r / (1 - r ^ 2 * R ^ 2) ^ 4)) =
          4 * R ^ 2 * (1 - R ^ 2) ^ 2 * (r ^ 6 * w r / (1 - r ^ 2 * R ^ 2) ^ 4) := by
        field_simp [h1R2.ne']
      linarith
  have hstep_int : ((1 - R ^ 2) / R ^ 2) * ∫ r in (0 : ℝ)..1,
        (D1 q r * (Y1 R q r * gpFn (Z1 R q r)) + D2 q r * (Y2 R q r * gpFn (Z2 R q r))) /
          (1 - r ^ 2 * R ^ 2) ^ 2 ≤
      4 * (1 - R ^ 2) ^ 3 * ∫ r in (0 : ℝ)..1, r ^ 6 * w r / (1 - r ^ 2 * R ^ 2) ^ 4 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by norm_num) (hi_lhs.const_mul _) (hi_r6.const_mul _) hpt1
  have h1R2 : 0 < 1 - R ^ 2 := by nlinarith only [hR0, hR1]
  have hfinal : 4 * (1 - R ^ 2) ^ 3 * ∫ r in (0 : ℝ)..1, r ^ 6 * w r / (1 - r ^ 2 * R ^ 2) ^ 4 ≤ SVal q / 3 := by
    have hmul := mul_le_mul_of_nonneg_left h6le (show 0 ≤ (2 / 3 : ℝ) * (1 - R ^ 2) ^ 3 by positivity)
    have hcancel : (2 / 3 : ℝ) * (1 - R ^ 2) ^ 3 * (SVal q / 2 / (1 - R ^ 2) ^ 3) = SVal q / 3 := by
      field_simp [h1R2.ne']
    linarith
  linarith

private lemma Z_upper_bound {R q r : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Z2 R q r ≤ 4 * R ^ 2 * (1 - q) / (1 - R ^ 2 + 2 * Real.sqrt q) ^ 2 ∧
    Z1 R q r ≤ 4 * R ^ 2 * (1 - q) / (1 - R ^ 2 + 2 * Real.sqrt q) ^ 2 := by
  have hq1_lt : q < 1 := by linarith
  have hD1_p : 0 < D1 q r := D1_pos hq0 hr0 hr1
  have hD2_p : 0 < D2 q r := D2_pos hq1_lt hr0 hr1
  have hω : 0 < 1 - r ^ 2 * R ^ 2 := one_sub_sq_mul_sq_pos hR0 hR1 hr0 hr1
  have hZ2_le_Z1 : Z2 R q r ≤ Z1 R q r := by
    unfold Z1 Z2
    have hnum : 4 * r ^ 2 * R ^ 2 * (1 - r ^ 2) ^ 2 * q ≤ 4 * r ^ 2 * R ^ 2 * (1 - r ^ 2) ^ 2 * (1 - q) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hden : (1 - r ^ 2 * R ^ 2) ^ 2 * D1 q r ^ 2 ≤ (1 - r ^ 2 * R ^ 2) ^ 2 * D2 q r ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [D1_sq hq0.le, D2_sq hq1_lt.le]
      have : 4 * r ^ 2 * q ≤ 4 * r ^ 2 * (1 - q) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hden1_pos : 0 < (1 - r ^ 2 * R ^ 2) ^ 2 * D1 q r ^ 2 := by positivity
    calc 4 * r ^ 2 * R ^ 2 * (1 - r ^ 2) ^ 2 * q / ((1 - r ^ 2 * R ^ 2) ^ 2 * D2 q r ^ 2)
        ≤ 4 * r ^ 2 * R ^ 2 * (1 - r ^ 2) ^ 2 * q / ((1 - r ^ 2 * R ^ 2) ^ 2 * D1 q r ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hden1_pos hden
      _ ≤ 4 * r ^ 2 * R ^ 2 * (1 - r ^ 2) ^ 2 * (1 - q) / ((1 - r ^ 2 * R ^ 2) ^ 2 * D1 q r ^ 2) :=
          div_le_div_of_nonneg_right hnum hden1_pos.le
  suffices hZ1 : Z1 R q r ≤ 4 * R ^ 2 * (1 - q) / (1 - R ^ 2 + 2 * Real.sqrt q) ^ 2 by
    exact ⟨le_trans hZ2_le_Z1 hZ1, hZ1⟩
  unfold Z1
  set x := r ^ 2
  set a := R ^ 2
  set t := Real.sqrt q
  have hx0 : 0 ≤ x := sq_nonneg r
  have hx1 : x ≤ 1 := by dsimp only [x]; nlinarith only [hr0, hr1]
  have ha0 : 0 ≤ a := sq_nonneg R
  have ha1 : a < 1 := by dsimp only [a]; nlinarith only [hR0, hR1]
  have ht0 : 0 < t := Real.sqrt_pos.mpr hq0
  have ht_sq : t ^ 2 = q := Real.sq_sqrt hq0.le
  have h1xa : 0 < 1 - x * a := hω
  have hdenA : 0 < (1 - x * a) ^ 2 * D1 q r ^ 2 := by positivity
  have hdenB : 0 < (1 - a + 2 * t) ^ 2 := by positivity
  rw [div_le_div_iff₀ hdenA hdenB]
  have hkey : x * (1 - x) ^ 2 * (1 - a + 2 * t) ^ 2 ≤ (1 - x * a) ^ 2 * D1 q r ^ 2 := by
    rw [D1_sq hq0.le]
    change x * (1 - x) ^ 2 * (1 - a + 2 * t) ^ 2 ≤ (1 - x * a) ^ 2 * ((1 - x) ^ 2 + 4 * x * q)
    have hdecomp : (1 - x * a) ^ 2 * ((1 - x) ^ 2 + 4 * x * q) - x * (1 - x) ^ 2 * (1 - a + 2 * t) ^ 2 =
        (1 - x) ^ 2 * (1 - x) * (1 - a ^ 2 * x) +
        4 * t ^ 2 * x ^ 2 * (1 - a) * (2 - x - a * x) -
        4 * t * (1 - a) * x * (1 - x) ^ 2 := by
      rw [← ht_sq]; ring
    have h1 : (1 - a) * (1 - x) * (1 - x) ^ 2 ≤ (1 - x) ^ 2 * (1 - x) * (1 - a ^ 2 * x) := by
      have ha2 : a ^ 2 ≤ a := by nlinarith only [ha0, ha1]
      have h1a : 1 - a ≤ 1 - a ^ 2 * x := by
        have : a ^ 2 * x ≤ a * 1 := mul_le_mul ha2 hx1 hx0 ha0
        linarith
      have hnn : 0 ≤ (1 - x) ^ 2 * (1 - x) := by
        have : 0 ≤ 1 - x := sub_nonneg.mpr hx1
        positivity
      have hmul := mul_le_mul_of_nonneg_left h1a hnn
      linarith
    have h2 : (1 - a) * (1 - x) * (4 * t ^ 2 * x ^ 2) ≤ 4 * t ^ 2 * x ^ 2 * (1 - a) * (2 - x - a * x) := by
      have h2x : 1 - x ≤ 2 - x - a * x := by
        have : a * x ≤ 1 * 1 := mul_le_mul ha1.le hx1 hx0 (by norm_num)
        linarith
      have hnn : 0 ≤ 4 * t ^ 2 * x ^ 2 * (1 - a) := by
        have : 0 ≤ 1 - a := by linarith
        positivity
      have hmul := mul_le_mul_of_nonneg_left h2x hnn
      linarith
    have hsq : 0 ≤ (1 - a) * (1 - x) * ((1 - x) - 2 * t * x) ^ 2 := by
      have : 0 ≤ 1 - a := by linarith
      have : 0 ≤ 1 - x := sub_nonneg.mpr hx1
      positivity
    linarith
  have hfac : 0 ≤ 4 * a * (1 - q) := by
    have : 0 ≤ 1 - q := by linarith
    positivity
  have hmul := mul_le_mul_of_nonneg_left hkey hfac
  linarith [show 4 * r ^ 2 * R ^ 2 * (1 - r ^ 2) ^ 2 * (1 - q) * (1 - R ^ 2 + 2 * Real.sqrt q) ^ 2 =
      4 * a * (1 - q) * (x * (1 - x) ^ 2 * (1 - a + 2 * t) ^ 2) by dsimp only [x, a, t]; ring]

private lemma pB_bound {R q : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) :
    ((1 - R ^ 2) / R ^ 2) * ∫ r in (0 : ℝ)..1,
        (D1 q r * (gFn (Z1 R q r) - 1 - Z1 R q r * gpFn (Z1 R q r)) +
         D2 q r * (gFn (Z2 R q r) - 1 - Z2 R q r * gpFn (Z2 R q r))) /
          (1 - r ^ 2 * R ^ 2) ^ 2 ≤
      ((1 / 2) * ((4 * R ^ 2 * (1 - q) / (1 - R ^ 2 + 2 * Real.sqrt q) ^ 2) /
        (1 + 4 * R ^ 2 * (1 - q) / (1 - R ^ 2 + 2 * Real.sqrt q) ^ 2))) * RHSVal R q := by
  have hq1_lt : q < 1 := by linarith
  have hω_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - r ^ 2 * R ^ 2 :=
    fun r hr => one_sub_sq_mul_sq_pos hR0.le hR1 hr.1 hr.2
  set U := 4 * R ^ 2 * (1 - q) / (1 - R ^ 2 + 2 * Real.sqrt q) ^ 2
  set γ := (1 / 2 : ℝ) * (U / (1 + U))
  have hU_nn : 0 ≤ U := by
    dsimp only [U]
    have : 0 ≤ 1 - q := by linarith
    positivity
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; positivity
  have hfrac_mono : ∀ u : ℝ, 0 ≤ u → u ≤ U → u / (1 + u) ≤ U / (1 + U) := by
    intro u hu huU
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [hu, huU, hU_nn]
  have hpt : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      (D1 q r * (gFn (Z1 R q r) - 1 - Z1 R q r * gpFn (Z1 R q r)) +
       D2 q r * (gFn (Z2 R q r) - 1 - Z2 R q r * gpFn (Z2 R q r))) / (1 - r ^ 2 * R ^ 2) ^ 2 ≤
      γ * ((D1 q r * (gFn (Z1 R q r) - 1) + D2 q r * (gFn (Z2 R q r) - 1)) / (1 - r ^ 2 * R ^ 2) ^ 2) := by
    intro r hr
    have hD1 := D1_pos hq0 hr.1 hr.2
    have hD2 := D2_pos hq1_lt hr.1 hr.2
    have ⟨hZ2_le, hZ1_le⟩ := Z_upper_bound hR0.le hR1 hq0 hq1 hr.1 hr.2
    have hZ1_nn : 0 ≤ Z1 R q r := Z1_nonneg hq1_lt.le
    have hZ2_nn : 0 ≤ Z2 R q r := Z2_nonneg hq0.le
    have hg1_nn : 0 ≤ gFn (Z1 R q r) - 1 := by
      unfold gFn; have := mul_nonneg (Real.sqrt_nonneg (Z1 R q r)) (Real.arctan_nonneg.mpr (Real.sqrt_nonneg (Z1 R q r))); linarith
    have hg2_nn : 0 ≤ gFn (Z2 R q r) - 1 := by
      unfold gFn; have := mul_nonneg (Real.sqrt_nonneg (Z2 R q r)) (Real.arctan_nonneg.mpr (Real.sqrt_nonneg (Z2 R q r))); linarith
    have hb1 : gFn (Z1 R q r) - 1 - Z1 R q r * gpFn (Z1 R q r) ≤ γ * (gFn (Z1 R q r) - 1) := by
      have h1 := gFn_sub_one_sub_mul_gpFn_le hZ1_nn
      have h2 := hfrac_mono _ hZ1_nn hZ1_le
      have h3 : (1 / 2 : ℝ) * (Z1 R q r / (1 + Z1 R q r)) * (gFn (Z1 R q r) - 1) ≤ γ * (gFn (Z1 R q r) - 1) :=
        mul_le_mul_of_nonneg_right (by dsimp only [γ]; linarith) hg1_nn
      linarith
    have hb2 : gFn (Z2 R q r) - 1 - Z2 R q r * gpFn (Z2 R q r) ≤ γ * (gFn (Z2 R q r) - 1) := by
      have h1 := gFn_sub_one_sub_mul_gpFn_le hZ2_nn
      have h2 := hfrac_mono _ hZ2_nn hZ2_le
      have h3 : (1 / 2 : ℝ) * (Z2 R q r / (1 + Z2 R q r)) * (gFn (Z2 R q r) - 1) ≤ γ * (gFn (Z2 R q r) - 1) :=
        mul_le_mul_of_nonneg_right (by dsimp only [γ]; linarith) hg2_nn
      linarith
    have hnum : D1 q r * (gFn (Z1 R q r) - 1 - Z1 R q r * gpFn (Z1 R q r)) +
        D2 q r * (gFn (Z2 R q r) - 1 - Z2 R q r * gpFn (Z2 R q r)) ≤
        γ * (D1 q r * (gFn (Z1 R q r) - 1) + D2 q r * (gFn (Z2 R q r) - 1)) := by
      have h1 := mul_le_mul_of_nonneg_left hb1 hD1.le
      have h2 := mul_le_mul_of_nonneg_left hb2 hD2.le
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg (1 - r ^ 2 * R ^ 2))
    linarith [show γ * (D1 q r * (gFn (Z1 R q r) - 1) + D2 q r * (gFn (Z2 R q r) - 1)) / (1 - r ^ 2 * R ^ 2) ^ 2 =
      γ * ((D1 q r * (gFn (Z1 R q r) - 1) + D2 q r * (gFn (Z2 R q r) - 1)) / (1 - r ^ 2 * R ^ 2) ^ 2) by ring]
  have hi_rhs : IntervalIntegrable
      (fun r => (D1 q r * (gFn (Z1 R q r) - 1) + D2 q r * (gFn (Z2 R q r) - 1)) / (1 - r ^ 2 * R ^ 2) ^ 2)
      volume 0 1 := by
    have hc1 : ContinuousOn (fun r => gFn (Z1 R q r)) (Set.Icc 0 1) :=
      gFn_continuousOn.comp (Z1_continuousOn hR0.le hR1 hq0) (fun r _ => Z1_nonneg hq1_lt.le)
    have hc2 : ContinuousOn (fun r => gFn (Z2 R q r)) (Set.Icc 0 1) :=
      gFn_continuousOn.comp (Z2_continuousOn hR0.le hR1 hq1_lt) (fun r _ => Z2_nonneg hq0.le)
    have hc : ContinuousOn
        (fun r => (D1 q r * (gFn (Z1 R q r) - 1) + D2 q r * (gFn (Z2 R q r) - 1)) / (1 - r ^ 2 * R ^ 2) ^ 2)
        (Set.Icc 0 1) := by
      apply ContinuousOn.div
      · exact ((D1_continuousOn hq0).mul (hc1.sub continuousOn_const)).add
          ((D2_continuousOn hq1_lt).mul (hc2.sub continuousOn_const))
      · exact (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).pow 2
      · intro r hr; exact (sq_pos_of_pos (hω_pos r hr)).ne'
    exact hc.intervalIntegrable_of_Icc (by norm_num)
  have hi_lhs : IntervalIntegrable
      (fun r => (D1 q r * (gFn (Z1 R q r) - 1 - Z1 R q r * gpFn (Z1 R q r)) +
        D2 q r * (gFn (Z2 R q r) - 1 - Z2 R q r * gpFn (Z2 R q r))) / (1 - r ^ 2 * R ^ 2) ^ 2)
      volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    apply Integrable.mono' ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp (hi_rhs.const_mul γ))
    · have hmZ1c := ((Z1_continuousOn hR0.le hR1 hq0).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmZ2c := ((Z2_continuousOn hR0.le hR1 hq1_lt).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmg1 : AEStronglyMeasurable (fun r => gFn (Z1 R q r)) (volume.restrict (Set.Ioc 0 1)) :=
        ((gFn_continuousOn.comp (Z1_continuousOn hR0.le hR1 hq0) (fun r _ => Z1_nonneg hq1_lt.le)).mono
          Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmg2 : AEStronglyMeasurable (fun r => gFn (Z2 R q r)) (volume.restrict (Set.Ioc 0 1)) :=
        ((gFn_continuousOn.comp (Z2_continuousOn hR0.le hR1 hq1_lt) (fun r _ => Z2_nonneg hq0.le)).mono
          Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmgp1 : AEStronglyMeasurable (fun r => gpFn (Z1 R q r)) (volume.restrict (Set.Ioc 0 1)) :=
        (gpFn_measurable.comp_aemeasurable hmZ1c.aemeasurable).aestronglyMeasurable
      have hmgp2 : AEStronglyMeasurable (fun r => gpFn (Z2 R q r)) (volume.restrict (Set.Ioc 0 1)) :=
        (gpFn_measurable.comp_aemeasurable hmZ2c.aemeasurable).aestronglyMeasurable
      have hmD1 := ((D1_continuousOn hq0).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmD2 := ((D2_continuousOn hq1_lt).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmDen : AEStronglyMeasurable (fun r : ℝ => (1 - r ^ 2 * R ^ 2) ^ 2) (volume.restrict (Set.Ioc 0 1)) :=
        (by fun_prop : Continuous fun r : ℝ => (1 - r ^ 2 * R ^ 2) ^ 2).aestronglyMeasurable
      exact (((hmD1.mul ((hmg1.sub aestronglyMeasurable_const).sub (hmZ1c.mul hmgp1))).add
        (hmD2.mul ((hmg2.sub aestronglyMeasurable_const).sub (hmZ2c.mul hmgp2)))).aemeasurable.div hmDen.aemeasurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hr
      have hnn_term : ∀ u : ℝ, 0 ≤ u → 0 ≤ gFn u - 1 - u * gpFn u := by
        intro u hu
        have htan := gFn_tangent hu le_rfl
        have h0 : gFn 0 = 1 := by simp [gFn]
        linarith
      have hD1 := D1_pos hq0 hr'.1 hr'.2
      have hD2 := D2_pos hq1_lt hr'.1 hr'.2
      have hnn : 0 ≤ (D1 q r * (gFn (Z1 R q r) - 1 - Z1 R q r * gpFn (Z1 R q r)) +
          D2 q r * (gFn (Z2 R q r) - 1 - Z2 R q r * gpFn (Z2 R q r))) / (1 - r ^ 2 * R ^ 2) ^ 2 := by
        have h1 := hnn_term _ (Z1_nonneg (R := R) (r := r) hq1_lt.le)
        have h2 := hnn_term _ (Z2_nonneg (R := R) (r := r) hq0.le)
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hpt r hr'
  have hint_le : ∫ r in (0 : ℝ)..1,
      (D1 q r * (gFn (Z1 R q r) - 1 - Z1 R q r * gpFn (Z1 R q r)) +
       D2 q r * (gFn (Z2 R q r) - 1 - Z2 R q r * gpFn (Z2 R q r))) / (1 - r ^ 2 * R ^ 2) ^ 2 ≤
      γ * ∫ r in (0 : ℝ)..1,
        (D1 q r * (gFn (Z1 R q r) - 1) + D2 q r * (gFn (Z2 R q r) - 1)) / (1 - r ^ 2 * R ^ 2) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by norm_num) hi_lhs (hi_rhs.const_mul γ) hpt
  have hcoeff : 0 ≤ (1 - R ^ 2) / R ^ 2 := div_nonneg (by nlinarith) (sq_nonneg R)
  have hstep := mul_le_mul_of_nonneg_left hint_le hcoeff
  have hL1 := half1_bound hR0 hR1 hq0 hq1
  have hrew : (1 - R ^ 2) / R ^ 2 * (γ * ∫ r in (0 : ℝ)..1,
      (D1 q r * (gFn (Z1 R q r) - 1) + D2 q r * (gFn (Z2 R q r) - 1)) / (1 - r ^ 2 * R ^ 2) ^ 2) =
      γ * L1True R q := by unfold L1True; ring
  have hmul_L1 := mul_le_mul_of_nonneg_left hL1 hγ_nn
  linarith

private lemma integral_one_sub_sq_mul_pow (n : ℕ) :
    ∫ r in (0 : ℝ)..1, (1 - r ^ 2) * r ^ n = 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 3) := by
  have hfun : (fun r : ℝ => (1 - r ^ 2) * r ^ n) = fun r : ℝ => r ^ n - r ^ (n + 2) := by
    funext r; ring
  rw [hfun, intervalIntegral.integral_sub ((continuous_pow n).intervalIntegrable _ _)
      ((continuous_pow (n + 2)).intervalIntegrable _ _), integral_pow, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_ofNat]
  ring

private noncomputable def base_p (r : ℝ) : ℝ :=
  (1 - r ^ 2) * (1 - 3 / 2 * r ^ 4 + 7 / 10 * r ^ 8 - 1 / 5 * r ^ 12)

private noncomputable def w2_p (r : ℝ) : ℝ :=
  (1 - r ^ 2) * (3 / 2 * r ^ 4 - 21 / 4 * r ^ 8 + 39 / 5 * r ^ 12 -
    123 / 20 * r ^ 16 + 219 / 80 * r ^ 20 - 57 / 80 * r ^ 24 + 3 / 40 * r ^ 28)

private lemma base_p_continuous : Continuous base_p := by
  unfold base_p
  exact (continuous_const.sub (continuous_pow 2)).mul
    (((continuous_const.sub (continuous_const.mul (continuous_pow 4))).add
      (continuous_const.mul (continuous_pow 8))).sub
      (continuous_const.mul (continuous_pow 12)))

private lemma w2_p_continuous : Continuous w2_p := by
  unfold w2_p
  exact (continuous_const.sub (continuous_pow 2)).mul
    (((((((continuous_const.mul (continuous_pow 4)).sub (continuous_const.mul (continuous_pow 8))).add
      (continuous_const.mul (continuous_pow 12))).sub (continuous_const.mul (continuous_pow 16))).add
      (continuous_const.mul (continuous_pow 20))).sub (continuous_const.mul (continuous_pow 24))).add
      (continuous_const.mul (continuous_pow 28)))

private lemma RHS_poly_pt_bound {R q r : ℝ}
    (hR0 : 0 ≤ R) (hR1 : R < 1) (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (base_p r + (1 - 2 * q) ^ 2 * w2_p r) *
        (1 + (R ^ 2 * r ^ 2) + (R ^ 2 * r ^ 2) ^ 2 + (R ^ 2 * r ^ 2) ^ 3 + (R ^ 2 * r ^ 2) ^ 4 + (R ^ 2 * r ^ 2) ^ 5) ≤
      gq q r * ((1 - r ^ 2) / (1 - r ^ 2 * R ^ 2)) := by
  have hq1_lt : q < 1 := by linarith
  set a := R ^ 2
  have ha0 : 0 ≤ a := sq_nonneg R
  have ha1 : a < 1 := by dsimp only [a]; nlinarith only [hR0, hR1]
  have hω : 0 < 1 - r ^ 2 * a := one_sub_sq_mul_sq_pos hR0 hR1 hr0 hr1
  have hinv_sym : ∀ y : ℝ, 0 ≤ y → y < 1 →
      2 + (3 / 4 : ℝ) * y ^ 2 ≤ 1 / Real.sqrt (1 - y) + 1 / Real.sqrt (1 + y) := by
    intro y hy0 hy1
    have h1my : 0 < 1 - y := by linarith
    have h1py : 0 < 1 + y := by linarith
    have h1y2 : 0 < 1 - y ^ 2 := by nlinarith
    set L := 1 / Real.sqrt (1 - y) + 1 / Real.sqrt (1 + y)
    have hL_pos : 0 < L := by dsimp only [L]; positivity
    have hL_sq : L ^ 2 = 2 / (1 - y ^ 2) + 2 / Real.sqrt (1 - y ^ 2) := by
      dsimp only [L]
      have hs1 : Real.sqrt (1 - y) ^ 2 = 1 - y := Real.sq_sqrt h1my.le
      have hs2 : Real.sqrt (1 + y) ^ 2 = 1 + y := Real.sq_sqrt h1py.le
      have hmul : Real.sqrt (1 - y) * Real.sqrt (1 + y) = Real.sqrt (1 - y ^ 2) := by
        rw [← Real.sqrt_mul h1my.le]; congr 1; ring
      have h1 : (1 / Real.sqrt (1 - y) + 1 / Real.sqrt (1 + y)) ^ 2 =
          1 / (1 - y) + 1 / (1 + y) + 2 / Real.sqrt (1 - y ^ 2) := by
        rw [add_sq, div_pow, div_pow, one_pow, hs1, hs2, ← hmul]
        ring
      have h2 : 1 / (1 - y) + 1 / (1 + y) = 2 / (1 - y ^ 2) := by
        field_simp [h1my.ne', h1py.ne', h1y2.ne']
        ring
      linarith
    have hgeom : 1 + y ^ 2 + y ^ 4 ≤ 1 / (1 - y ^ 2) := by
      rw [le_div_iff₀ h1y2]
      have : 1 - (1 + y ^ 2 + y ^ 4) * (1 - y ^ 2) = y ^ 6 := by ring
      nlinarith [pow_nonneg hy0 6]
    have hsqrt_inv : 1 + y ^ 2 / 2 ≤ 1 / Real.sqrt (1 - y ^ 2) := by
      have h12p : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr h1y2
      rw [le_div_iff₀ h12p]
      have h1 : (1 + y ^ 2 / 2) ^ 2 * (1 - y ^ 2) ≤ 1 := by
        have : 1 - (1 + y ^ 2 / 2) ^ 2 * (1 - y ^ 2) = y ^ 4 * (3 + y ^ 2) / 4 := by ring
        have : 0 ≤ y ^ 4 * (3 + y ^ 2) / 4 := by positivity
        linarith
      have h2 : ((1 + y ^ 2 / 2) * Real.sqrt (1 - y ^ 2)) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h1y2.le]; linarith
      nlinarith [mul_nonneg (show 0 ≤ 1 + y ^ 2 / 2 by positivity) h12p.le]
    have hsq_le : (2 + (3 / 4 : ℝ) * y ^ 2) ^ 2 ≤ L ^ 2 := by
      rw [hL_sq]
      have hrew1 : 2 / (1 - y ^ 2) = 2 * (1 / (1 - y ^ 2)) := by ring
      have hrew2 : 2 / Real.sqrt (1 - y ^ 2) = 2 * (1 / Real.sqrt (1 - y ^ 2)) := by ring
      have hsq_exp : (2 + (3 / 4 : ℝ) * y ^ 2) ^ 2 = 4 + 3 * y ^ 2 + 9 / 16 * y ^ 4 := by ring
      linarith [pow_nonneg hy0 4]
    nlinarith [show 0 ≤ 2 + (3 / 4 : ℝ) * y ^ 2 by positivity]
  have hp0_le : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 1 - u / 2 + u ^ 2 / 5 ≤ 1 / Real.sqrt (1 + u) := by
    intro u hu0 hu1
    have hp_nn : 0 ≤ 1 - u / 2 + u ^ 2 / 5 := by nlinarith
    have hsq_pos : 0 < Real.sqrt (1 + u) := Real.sqrt_pos.mpr (by linarith)
    rw [le_div_iff₀ hsq_pos]
    have h1 : (1 - u / 2 + u ^ 2 / 5) ^ 2 * (1 + u) ≤ 1 := by
      have : 1 - (1 - u / 2 + u ^ 2 / 5) ^ 2 * (1 + u) =
          u ^ 2 * (1 / 50 + (1 - u) * (24 / 100 + (3 - 2 * u) ^ 2 / 100)) := by ring
      have : 0 ≤ u ^ 2 * (1 / 50 + (1 - u) * (24 / 100 + (3 - 2 * u) ^ 2 / 100)) := by
        have : 0 ≤ 1 - u := sub_nonneg.mpr hu1
        positivity
      linarith
    have h2 : ((1 - u / 2 + u ^ 2 / 5) * Real.sqrt (1 + u)) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
    nlinarith [mul_nonneg hp_nn hsq_pos.le]
  have hp2_le : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 1 - 2 * u + 3 / 2 * u ^ 2 - 1 / 4 * u ^ 3 ≤ 1 / (1 + u) ^ 2 := by
    intro u hu0 hu1
    rw [le_div_iff₀ (by positivity : 0 < (1 + u) ^ 2)]
    have : 1 - (1 - 2 * u + 3 / 2 * u ^ 2 - 1 / 4 * u ^ 3) * (1 + u) ^ 2 =
        1 / 4 * u ^ 2 * (1 - u) * (6 + u * (3 - u)) := by ring
    have : 0 ≤ 1 / 4 * u ^ 2 * (1 - u) * (6 + u * (3 - u)) := by
      have : 0 ≤ 1 - u := sub_nonneg.mpr hu1
      have : 0 ≤ 3 - u := by linarith
      positivity
    linarith
  set t := r ^ 2
  set u := r ^ 4
  set A := 1 + u
  set y := 2 * t * (1 - 2 * q) / A
  have ht0 : 0 ≤ t := sq_nonneg r
  have ht1 : t ≤ 1 := by dsimp only [t]; nlinarith only [hr0, hr1]
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by
    have : u = t ^ 2 := by dsimp only [u, t]; ring
    rw [this]; nlinarith only [ht0, ht1]
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  have hy0 : 0 ≤ y := by
    dsimp only [y]
    have : 0 ≤ 1 - 2 * q := by linarith
    positivity
  have hy1 : y < 1 := by
    dsimp only [y, A, u, t]
    rw [div_lt_one hA_pos]
    have h1 : 2 * r ^ 2 * (1 - 2 * q) < 2 * r ^ 2 ∨ r = 0 := by
      by_cases hrz : r = 0
      · exact Or.inr hrz
      · left; have : 0 < r ^ 2 := sq_pos_of_pos (lt_of_le_of_ne hr0 (Ne.symm hrz)); nlinarith
    rcases h1 with hlt | hrz
    · nlinarith [sq_nonneg (1 - r ^ 2)]
    · subst hrz; norm_num
  have hD1_eq : D1 q r = Real.sqrt A * Real.sqrt (1 - y) := by
    rw [← Real.sqrt_mul hA_pos.le]
    unfold D1; congr 1
    dsimp only [A, y, u, t]; field_simp [hA_pos.ne']; ring
  have hD2_eq : D2 q r = Real.sqrt A * Real.sqrt (1 + y) := by
    rw [← Real.sqrt_mul hA_pos.le]
    unfold D2; congr 1
    dsimp only [A, y, u, t]; field_simp [hA_pos.ne']; ring
  have hgq_ge1 : (1 - u) * (1 / Real.sqrt A) +
      (3 / 2) * (1 - 2 * q) ^ 2 * (1 - u) * u * (1 / Real.sqrt A) * (1 / A ^ 2) ≤ gq q r := by
    unfold gq
    rw [hD1_eq, hD2_eq]
    have h1 := hinv_sym y hy0 hy1
    have hfact : ((1 - r ^ 4) / 2) * (1 / (Real.sqrt A * Real.sqrt (1 - y)) +
        1 / (Real.sqrt A * Real.sqrt (1 + y))) =
        ((1 - u) / 2) * (1 / Real.sqrt A) * (1 / Real.sqrt (1 - y) + 1 / Real.sqrt (1 + y)) := by
      dsimp only [u]; ring
    rw [hfact]
    have hnn : 0 ≤ ((1 - u) / 2) * (1 / Real.sqrt A) := by
      have : 0 ≤ 1 - u := sub_nonneg.mpr hu1
      positivity
    have h2 := mul_le_mul_of_nonneg_left h1 hnn
    have h3 : ((1 - u) / 2) * (1 / Real.sqrt A) * (2 + (3 / 4 : ℝ) * y ^ 2) =
        (1 - u) * (1 / Real.sqrt A) +
        (3 / 2) * (1 - 2 * q) ^ 2 * (1 - u) * u * (1 / Real.sqrt A) * (1 / A ^ 2) := by
      dsimp only [y, u, t]; field_simp [hA_pos.ne']; ring
    linarith
  have hp0_v := hp0_le u hu0 hu1
  have hp2_v := hp2_le u hu0 hu1
  have hp0_nn : 0 ≤ 1 - u / 2 + u ^ 2 / 5 := by nlinarith only [hu0, hu1]
  have hp2_nn : 0 ≤ 1 - 2 * u + 3 / 2 * u ^ 2 - 1 / 4 * u ^ 3 := by
    have hfac : 1 - 2 * u + 3 / 2 * u ^ 2 - 1 / 4 * u ^ 3 = (1 - u) ^ 2 + 1 / 2 * u ^ 2 * (1 - u / 2) := by ring
    have : 0 ≤ 1 - u / 2 := by linarith
    rw [hfac]; positivity
  have hprod_p : (1 - u / 2 + u ^ 2 / 5) * (1 - 2 * u + 3 / 2 * u ^ 2 - 1 / 4 * u ^ 3) ≤
      (1 / Real.sqrt A) * (1 / A ^ 2) :=
    mul_le_mul hp0_v hp2_v hp2_nn (by positivity)
  have hgq_poly : (1 - u) * (1 - u / 2 + u ^ 2 / 5) +
      (3 / 2) * (1 - 2 * q) ^ 2 * (1 - u) * u *
        ((1 - u / 2 + u ^ 2 / 5) * (1 - 2 * u + 3 / 2 * u ^ 2 - 1 / 4 * u ^ 3)) ≤ gq q r := by
    have h1 : (1 - u) * (1 - u / 2 + u ^ 2 / 5) ≤ (1 - u) * (1 / Real.sqrt A) :=
      mul_le_mul_of_nonneg_left hp0_v (sub_nonneg.mpr hu1)
    have h2 : (3 / 2) * (1 - 2 * q) ^ 2 * (1 - u) * u *
        ((1 - u / 2 + u ^ 2 / 5) * (1 - 2 * u + 3 / 2 * u ^ 2 - 1 / 4 * u ^ 3)) ≤
        (3 / 2) * (1 - 2 * q) ^ 2 * (1 - u) * u * ((1 / Real.sqrt A) * (1 / A ^ 2)) :=
      mul_le_mul_of_nonneg_left hprod_p (by have : 0 ≤ 1 - u := sub_nonneg.mpr hu1; positivity)
    linarith
  have hid_poly : base_p r + (1 - 2 * q) ^ 2 * w2_p r =
      (1 - r ^ 2) * ((1 - u) * (1 - u / 2 + u ^ 2 / 5) +
        (3 / 2) * (1 - 2 * q) ^ 2 * (1 - u) * u *
          ((1 - u / 2 + u ^ 2 / 5) * (1 - 2 * u + 3 / 2 * u ^ 2 - 1 / 4 * u ^ 3))) := by
    unfold base_p w2_p; dsimp only [u]; ring
  have hpoly_le : base_p r + (1 - 2 * q) ^ 2 * w2_p r ≤ gq q r * (1 - r ^ 2) := by
    rw [hid_poly]
    have := mul_le_mul_of_nonneg_left hgq_poly (sub_nonneg.mpr ht1)
    linarith
  have hgeom : 1 + (a * r ^ 2) + (a * r ^ 2) ^ 2 + (a * r ^ 2) ^ 3 + (a * r ^ 2) ^ 4 + (a * r ^ 2) ^ 5 ≤
      1 / (1 - r ^ 2 * a) := by
    rw [le_div_iff₀ hω]
    have : 1 - (1 + (a * r ^ 2) + (a * r ^ 2) ^ 2 + (a * r ^ 2) ^ 3 + (a * r ^ 2) ^ 4 + (a * r ^ 2) ^ 5) *
        (1 - r ^ 2 * a) = (a * r ^ 2) ^ 6 := by ring
    have hpow6 : 0 ≤ (a * r ^ 2) ^ 6 := pow_nonneg (mul_nonneg ha0 ht0) 6
    linarith
  have hgeom_nn : 0 ≤ 1 + (a * r ^ 2) + (a * r ^ 2) ^ 2 + (a * r ^ 2) ^ 3 + (a * r ^ 2) ^ 4 + (a * r ^ 2) ^ 5 := by
    positivity
  have hmul := mul_le_mul hpoly_le hgeom hgeom_nn (by
    have h1 : 0 ≤ 1 - r ^ 2 := sub_nonneg.mpr ht1
    have hgq_nn : 0 ≤ gq q r := by
      unfold gq
      have : 0 ≤ 1 - r ^ 4 := one_sub_pow_four_nonneg hr0 hr1
      have := D1_pos hq0 hr0 hr1
      have := D2_pos hq1_lt hr0 hr1
      positivity
    positivity)
  linarith [show gq q r * (1 - r ^ 2) * (1 / (1 - r ^ 2 * a)) = gq q r * ((1 - r ^ 2) / (1 - r ^ 2 * a)) by ring]

private lemma base_p_moments :
    (593 / 1000 : ℝ) ≤ (∫ r in (0 : ℝ)..1, base_p r * r ^ (2 * 0)) ∧
    (93 / 1000 : ℝ) ≤ (∫ r in (0 : ℝ)..1, base_p r * r ^ (2 * 1)) ∧
    (4 / 125 : ℝ) ≤ (∫ r in (0 : ℝ)..1, base_p r * r ^ (2 * 2)) ∧
    (3 / 200 : ℝ) ≤ (∫ r in (0 : ℝ)..1, base_p r * r ^ (2 * 3)) ∧
    (1 / 125 : ℝ) ≤ (∫ r in (0 : ℝ)..1, base_p r * r ^ (2 * 4)) ∧
    (1 / 200 : ℝ) ≤ (∫ r in (0 : ℝ)..1, base_p r * r ^ (2 * 5)) := by
  have hint_base : ∀ k : ℕ,
      ∫ r in (0 : ℝ)..1, base_p r * r ^ (2 * k) =
        (1 / (2 * k + 1 : ℝ) - 1 / (2 * k + 3 : ℝ)) -
        3 / 2 * (1 / (2 * k + 5 : ℝ) - 1 / (2 * k + 7 : ℝ)) +
        7 / 10 * (1 / (2 * k + 9 : ℝ) - 1 / (2 * k + 11 : ℝ)) -
        1 / 5 * (1 / (2 * k + 13 : ℝ) - 1 / (2 * k + 15 : ℝ)) := by
    intro k
    have hfun : (fun r : ℝ => base_p r * r ^ (2 * k)) =
        fun r : ℝ =>
          (1 - r ^ 2) * r ^ (2 * k) -
          (3 / 2 : ℝ) * ((1 - r ^ 2) * r ^ (2 * k + 4)) +
          (7 / 10 : ℝ) * ((1 - r ^ 2) * r ^ (2 * k + 8)) -
          (1 / 5 : ℝ) * ((1 - r ^ 2) * r ^ (2 * k + 12)) := by
      funext r; unfold base_p; ring
    rw [hfun]
    have hi : ∀ m : ℕ, IntervalIntegrable (fun r : ℝ => (1 - r ^ 2) * r ^ m) volume 0 1 :=
      fun m => ((continuous_const.sub (continuous_pow 2)).mul (continuous_pow m)).intervalIntegrable _ _
    have ht0 : IntervalIntegrable (fun r : ℝ => (1 - r ^ 2) * r ^ (2 * k)) volume 0 1 := hi (2 * k)
    have ht1 : IntervalIntegrable (fun r : ℝ => (3 / 2 : ℝ) * ((1 - r ^ 2) * r ^ (2 * k + 4))) volume 0 1 :=
      (hi (2 * k + 4)).const_mul (3 / 2 : ℝ)
    have ht2 : IntervalIntegrable (fun r : ℝ => (7 / 10 : ℝ) * ((1 - r ^ 2) * r ^ (2 * k + 8))) volume 0 1 :=
      (hi (2 * k + 8)).const_mul (7 / 10 : ℝ)
    have ht3 : IntervalIntegrable (fun r : ℝ => (1 / 5 : ℝ) * ((1 - r ^ 2) * r ^ (2 * k + 12))) volume 0 1 :=
      (hi (2 * k + 12)).const_mul (1 / 5 : ℝ)
    rw [intervalIntegral.integral_sub ((ht0.sub ht1).add ht2) ht3,
        intervalIntegral.integral_add (ht0.sub ht1) ht2,
        intervalIntegral.integral_sub ht0 ht1,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_one_sub_sq_mul_pow, integral_one_sub_sq_mul_pow, integral_one_sub_sq_mul_pow, integral_one_sub_sq_mul_pow]
    push_cast; ring
  exact ⟨by rw [hint_base 0]; norm_num, by rw [hint_base 1]; norm_num, by rw [hint_base 2]; norm_num,
    by rw [hint_base 3]; norm_num, by rw [hint_base 4]; norm_num, by rw [hint_base 5]; norm_num⟩

private lemma w2_p_moments :
    (3 / 100 : ℝ) ≤ (∫ r in (0 : ℝ)..1, w2_p r * r ^ (2 * 0)) ∧
    (3 / 250 : ℝ) ≤ (∫ r in (0 : ℝ)..1, w2_p r * r ^ (2 * 1)) ∧
    (1 / 200 : ℝ) ≤ (∫ r in (0 : ℝ)..1, w2_p r * r ^ (2 * 2)) ∧
    (3 / 1000 : ℝ) ≤ (∫ r in (0 : ℝ)..1, w2_p r * r ^ (2 * 3)) ∧
    (1 / 1000 : ℝ) ≤ (∫ r in (0 : ℝ)..1, w2_p r * r ^ (2 * 4)) ∧
    (1 / 1000 : ℝ) ≤ (∫ r in (0 : ℝ)..1, w2_p r * r ^ (2 * 5)) := by
  have hint_w2 : ∀ k : ℕ,
      ∫ r in (0 : ℝ)..1, w2_p r * r ^ (2 * k) =
        3 / 2 * (1 / (2 * k + 5 : ℝ) - 1 / (2 * k + 7 : ℝ)) -
        21 / 4 * (1 / (2 * k + 9 : ℝ) - 1 / (2 * k + 11 : ℝ)) +
        39 / 5 * (1 / (2 * k + 13 : ℝ) - 1 / (2 * k + 15 : ℝ)) -
        123 / 20 * (1 / (2 * k + 17 : ℝ) - 1 / (2 * k + 19 : ℝ)) +
        219 / 80 * (1 / (2 * k + 21 : ℝ) - 1 / (2 * k + 23 : ℝ)) -
        57 / 80 * (1 / (2 * k + 25 : ℝ) - 1 / (2 * k + 27 : ℝ)) +
        3 / 40 * (1 / (2 * k + 29 : ℝ) - 1 / (2 * k + 31 : ℝ)) := by
    intro k
    have hfun : (fun r : ℝ => w2_p r * r ^ (2 * k)) =
        fun r : ℝ =>
          (3 / 2 : ℝ) * ((1 - r ^ 2) * r ^ (2 * k + 4)) -
          (21 / 4 : ℝ) * ((1 - r ^ 2) * r ^ (2 * k + 8)) +
          (39 / 5 : ℝ) * ((1 - r ^ 2) * r ^ (2 * k + 12)) -
          (123 / 20 : ℝ) * ((1 - r ^ 2) * r ^ (2 * k + 16)) +
          (219 / 80 : ℝ) * ((1 - r ^ 2) * r ^ (2 * k + 20)) -
          (57 / 80 : ℝ) * ((1 - r ^ 2) * r ^ (2 * k + 24)) +
          (3 / 40 : ℝ) * ((1 - r ^ 2) * r ^ (2 * k + 28)) := by
      funext r; unfold w2_p; ring
    rw [hfun]
    have hi : ∀ m : ℕ, IntervalIntegrable (fun r : ℝ => (1 - r ^ 2) * r ^ m) volume 0 1 :=
      fun m => ((continuous_const.sub (continuous_pow 2)).mul (continuous_pow m)).intervalIntegrable _ _
    have ht0 : IntervalIntegrable (fun r : ℝ => (3 / 2 : ℝ) * ((1 - r ^ 2) * r ^ (2 * k + 4))) volume 0 1 :=
      (hi (2 * k + 4)).const_mul (3 / 2 : ℝ)
    have ht1 : IntervalIntegrable (fun r : ℝ => (21 / 4 : ℝ) * ((1 - r ^ 2) * r ^ (2 * k + 8))) volume 0 1 :=
      (hi (2 * k + 8)).const_mul (21 / 4 : ℝ)
    have ht2 : IntervalIntegrable (fun r : ℝ => (39 / 5 : ℝ) * ((1 - r ^ 2) * r ^ (2 * k + 12))) volume 0 1 :=
      (hi (2 * k + 12)).const_mul (39 / 5 : ℝ)
    have ht3 : IntervalIntegrable (fun r : ℝ => (123 / 20 : ℝ) * ((1 - r ^ 2) * r ^ (2 * k + 16))) volume 0 1 :=
      (hi (2 * k + 16)).const_mul (123 / 20 : ℝ)
    have ht4 : IntervalIntegrable (fun r : ℝ => (219 / 80 : ℝ) * ((1 - r ^ 2) * r ^ (2 * k + 20))) volume 0 1 :=
      (hi (2 * k + 20)).const_mul (219 / 80 : ℝ)
    have ht5 : IntervalIntegrable (fun r : ℝ => (57 / 80 : ℝ) * ((1 - r ^ 2) * r ^ (2 * k + 24))) volume 0 1 :=
      (hi (2 * k + 24)).const_mul (57 / 80 : ℝ)
    have ht6 : IntervalIntegrable (fun r : ℝ => (3 / 40 : ℝ) * ((1 - r ^ 2) * r ^ (2 * k + 28))) volume 0 1 :=
      (hi (2 * k + 28)).const_mul (3 / 40 : ℝ)
    rw [intervalIntegral.integral_add (((((ht0.sub ht1).add ht2).sub ht3).add ht4).sub ht5) ht6,
        intervalIntegral.integral_sub ((((ht0.sub ht1).add ht2).sub ht3).add ht4) ht5,
        intervalIntegral.integral_add (((ht0.sub ht1).add ht2).sub ht3) ht4,
        intervalIntegral.integral_sub ((ht0.sub ht1).add ht2) ht3,
        intervalIntegral.integral_add (ht0.sub ht1) ht2,
        intervalIntegral.integral_sub ht0 ht1,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        integral_one_sub_sq_mul_pow, integral_one_sub_sq_mul_pow,
        integral_one_sub_sq_mul_pow, integral_one_sub_sq_mul_pow,
        integral_one_sub_sq_mul_pow, integral_one_sub_sq_mul_pow,
        integral_one_sub_sq_mul_pow]
    push_cast; ring
  exact ⟨by rw [hint_w2 0]; norm_num, by rw [hint_w2 1]; norm_num, by rw [hint_w2 2]; norm_num,
    by rw [hint_w2 3]; norm_num, by rw [hint_w2 4]; norm_num, by rw [hint_w2 5]; norm_num⟩

private lemma RHS_poly_lower_bound {R q : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) :
    ((593 / 1000 : ℝ) + (93 / 1000 : ℝ) * (R ^ 2) ^ 1 + (4 / 125 : ℝ) * (R ^ 2) ^ 2 +
      (3 / 200 : ℝ) * (R ^ 2) ^ 3 + (1 / 125 : ℝ) * (R ^ 2) ^ 4 + (1 / 200 : ℝ) * (R ^ 2) ^ 5) +
    (1 - 2 * q) ^ 2 *
      ((3 / 100 : ℝ) + (3 / 250 : ℝ) * (R ^ 2) ^ 1 + (1 / 200 : ℝ) * (R ^ 2) ^ 2 +
        (3 / 1000 : ℝ) * (R ^ 2) ^ 3 + (1 / 1000 : ℝ) * (R ^ 2) ^ 4 + (1 / 1000 : ℝ) * (R ^ 2) ^ 5) ≤
      RHSVal R q := by
  have hq1_lt : q < 1 := by linarith
  set a := R ^ 2
  have ha0 : 0 ≤ a := sq_nonneg R
  have hω_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - r ^ 2 * a :=
    fun r hr => one_sub_sq_mul_sq_pos hR0 hR1 hr.1 hr.2
  have ⟨hb0, hb1, hb2, hb3, hb4, hb5⟩ := base_p_moments
  have ⟨hw0, hw1, hw2, hw3, hw4, hw5⟩ := w2_p_moments
  have hi_rhs : IntervalIntegrable (fun r => gq q r * ((1 - r ^ 2) / (1 - r ^ 2 * a))) volume 0 1 := by
    have hc : ContinuousOn (fun r => gq q r * ((1 - r ^ 2) / (1 - r ^ 2 * a))) (Set.Icc 0 1) := by
      apply ContinuousOn.mul (gq_continuousOn hq0 hq1_lt)
      exact (continuousOn_const.sub (continuousOn_pow 2)).div
        (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const))
        (fun r hr => (hω_pos r hr).ne')
    exact hc.intervalIntegrable_of_Icc (by norm_num)
  have hcb : Continuous base_p := base_p_continuous
  have hcw : Continuous w2_p := w2_p_continuous
  have hcP : Continuous (fun r : ℝ =>
      1 + (a * r ^ 2) + (a * r ^ 2) ^ 2 + (a * r ^ 2) ^ 3 + (a * r ^ 2) ^ 4 + (a * r ^ 2) ^ 5) := by
    have h1 : Continuous (fun r : ℝ => a * r ^ 2) := continuous_const.mul (continuous_pow 2)
    exact ((((continuous_const.add h1).add (h1.pow 2)).add (h1.pow 3)).add (h1.pow 4)).add (h1.pow 5)
  have hi_lhs : IntervalIntegrable
      (fun r => (base_p r + (1 - 2 * q) ^ 2 * w2_p r) *
        (1 + (a * r ^ 2) + (a * r ^ 2) ^ 2 + (a * r ^ 2) ^ 3 + (a * r ^ 2) ^ 4 + (a * r ^ 2) ^ 5))
      volume 0 1 :=
    ((hcb.add (continuous_const.mul hcw)).mul hcP).intervalIntegrable _ _
  have hmono : ∫ r in (0 : ℝ)..1, (base_p r + (1 - 2 * q) ^ 2 * w2_p r) *
      (1 + (a * r ^ 2) + (a * r ^ 2) ^ 2 + (a * r ^ 2) ^ 3 + (a * r ^ 2) ^ 4 + (a * r ^ 2) ^ 5) ≤ RHSVal R q := by
    unfold RHSVal
    exact intervalIntegral.integral_mono_on (by norm_num) hi_lhs hi_rhs
      (fun r hr => RHS_poly_pt_bound hR0 hR1 hq0 hq1 hr.1 hr.2)
  -- Expand integral of LHS into sum of base_p * r^(2k) and w2_p * r^(2k)
  have hexp_int : ∫ r in (0 : ℝ)..1, (base_p r + (1 - 2 * q) ^ 2 * w2_p r) *
        (1 + (a * r ^ 2) + (a * r ^ 2) ^ 2 + (a * r ^ 2) ^ 3 + (a * r ^ 2) ^ 4 + (a * r ^ 2) ^ 5) =
      ((∫ r in (0 : ℝ)..1, base_p r * r ^ (2 * 0)) +
       a ^ 1 * (∫ r in (0 : ℝ)..1, base_p r * r ^ (2 * 1)) +
       a ^ 2 * (∫ r in (0 : ℝ)..1, base_p r * r ^ (2 * 2)) +
       a ^ 3 * (∫ r in (0 : ℝ)..1, base_p r * r ^ (2 * 3)) +
       a ^ 4 * (∫ r in (0 : ℝ)..1, base_p r * r ^ (2 * 4)) +
       a ^ 5 * (∫ r in (0 : ℝ)..1, base_p r * r ^ (2 * 5))) +
      (1 - 2 * q) ^ 2 *
      ((∫ r in (0 : ℝ)..1, w2_p r * r ^ (2 * 0)) +
       a ^ 1 * (∫ r in (0 : ℝ)..1, w2_p r * r ^ (2 * 1)) +
       a ^ 2 * (∫ r in (0 : ℝ)..1, w2_p r * r ^ (2 * 2)) +
       a ^ 3 * (∫ r in (0 : ℝ)..1, w2_p r * r ^ (2 * 3)) +
       a ^ 4 * (∫ r in (0 : ℝ)..1, w2_p r * r ^ (2 * 4)) +
       a ^ 5 * (∫ r in (0 : ℝ)..1, w2_p r * r ^ (2 * 5))) := by
    have hpoly6 : ∀ (f : ℝ → ℝ), Continuous f →
        ∫ r in (0 : ℝ)..1, f r * (1 + (a * r ^ 2) + (a * r ^ 2) ^ 2 + (a * r ^ 2) ^ 3 + (a * r ^ 2) ^ 4 + (a * r ^ 2) ^ 5) =
          (∫ r in (0 : ℝ)..1, f r * r ^ (2 * 0)) +
          a ^ 1 * (∫ r in (0 : ℝ)..1, f r * r ^ (2 * 1)) +
          a ^ 2 * (∫ r in (0 : ℝ)..1, f r * r ^ (2 * 2)) +
          a ^ 3 * (∫ r in (0 : ℝ)..1, f r * r ^ (2 * 3)) +
          a ^ 4 * (∫ r in (0 : ℝ)..1, f r * r ^ (2 * 4)) +
          a ^ 5 * (∫ r in (0 : ℝ)..1, f r * r ^ (2 * 5)) := by
      intro f hf
      have hfi : ∀ k : ℕ, IntervalIntegrable (fun r : ℝ => a ^ k * (f r * r ^ (2 * k))) volume 0 1 := fun k =>
        (continuous_const.mul (hf.mul (continuous_pow (2 * k)))).intervalIntegrable 0 1
      have hsum : (fun r : ℝ => f r * (1 + (a * r ^ 2) + (a * r ^ 2) ^ 2 + (a * r ^ 2) ^ 3 + (a * r ^ 2) ^ 4 + (a * r ^ 2) ^ 5)) =
          fun r : ℝ => ∑ k ∈ Finset.range 6, a ^ k * (f r * r ^ (2 * k)) := by
        funext r
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        ring
      rw [hsum, intervalIntegral.integral_finsetSum (fun k _ => hfi k)]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        intervalIntegral.integral_const_mul, pow_zero, one_mul]
    have hi_bP : IntervalIntegrable (fun r : ℝ =>
        base_p r * (1 + (a * r ^ 2) + (a * r ^ 2) ^ 2 + (a * r ^ 2) ^ 3 + (a * r ^ 2) ^ 4 + (a * r ^ 2) ^ 5)) volume 0 1 :=
      (hcb.mul hcP).intervalIntegrable 0 1
    have hcwP : Continuous (fun r : ℝ =>
        w2_p r * (1 + (a * r ^ 2) + (a * r ^ 2) ^ 2 + (a * r ^ 2) ^ 3 + (a * r ^ 2) ^ 4 + (a * r ^ 2) ^ 5)) :=
      hcw.mul hcP
    have hi_wP : IntervalIntegrable (fun r : ℝ =>
        (1 - 2 * q) ^ 2 * (w2_p r * (1 + (a * r ^ 2) + (a * r ^ 2) ^ 2 + (a * r ^ 2) ^ 3 + (a * r ^ 2) ^ 4 + (a * r ^ 2) ^ 5))) volume 0 1 :=
      (hcwP.intervalIntegrable 0 1).const_mul ((1 - 2 * q) ^ 2)
    have hsplit_fun : (fun r : ℝ => (base_p r + (1 - 2 * q) ^ 2 * w2_p r) *
          (1 + (a * r ^ 2) + (a * r ^ 2) ^ 2 + (a * r ^ 2) ^ 3 + (a * r ^ 2) ^ 4 + (a * r ^ 2) ^ 5)) =
        fun r : ℝ =>
          base_p r * (1 + (a * r ^ 2) + (a * r ^ 2) ^ 2 + (a * r ^ 2) ^ 3 + (a * r ^ 2) ^ 4 + (a * r ^ 2) ^ 5) +
          (1 - 2 * q) ^ 2 * (w2_p r * (1 + (a * r ^ 2) + (a * r ^ 2) ^ 2 + (a * r ^ 2) ^ 3 + (a * r ^ 2) ^ 4 + (a * r ^ 2) ^ 5)) := by
      funext r; rw [add_mul, mul_assoc]
    rw [hsplit_fun, intervalIntegral.integral_add hi_bP hi_wP,
        intervalIntegral.integral_const_mul, hpoly6 base_p hcb, hpoly6 w2_p hcw]
  rw [hexp_int] at hmono
  have ha1_nn : 0 ≤ a ^ 1 := by positivity
  have ha2_nn : 0 ≤ a ^ 2 := by positivity
  have ha3_nn : 0 ≤ a ^ 3 := by positivity
  have ha4_nn : 0 ≤ a ^ 4 := by positivity
  have ha5_nn : 0 ≤ a ^ 5 := by positivity
  have hw_nn : 0 ≤ (1 - 2 * q) ^ 2 := sq_nonneg _
  have hm_b1 := mul_le_mul_of_nonneg_left hb1 ha1_nn
  have hm_b2 := mul_le_mul_of_nonneg_left hb2 ha2_nn
  have hm_b3 := mul_le_mul_of_nonneg_left hb3 ha3_nn
  have hm_b4 := mul_le_mul_of_nonneg_left hb4 ha4_nn
  have hm_b5 := mul_le_mul_of_nonneg_left hb5 ha5_nn
  have hm_w1 := mul_le_mul_of_nonneg_left hw1 ha1_nn
  have hm_w2 := mul_le_mul_of_nonneg_left hw2 ha2_nn
  have hm_w3 := mul_le_mul_of_nonneg_left hw3 ha3_nn
  have hm_w4 := mul_le_mul_of_nonneg_left hw4 ha4_nn
  have hm_w5 := mul_le_mul_of_nonneg_left hw5 ha5_nn
  have hw_sum : (3 / 100 : ℝ) + (3 / 250 : ℝ) * a ^ 1 + (1 / 200 : ℝ) * a ^ 2 +
      (3 / 1000 : ℝ) * a ^ 3 + (1 / 1000 : ℝ) * a ^ 4 + (1 / 1000 : ℝ) * a ^ 5 ≤
      (∫ r in (0 : ℝ)..1, w2_p r * r ^ (2 * 0)) +
      a ^ 1 * (∫ r in (0 : ℝ)..1, w2_p r * r ^ (2 * 1)) +
      a ^ 2 * (∫ r in (0 : ℝ)..1, w2_p r * r ^ (2 * 2)) +
      a ^ 3 * (∫ r in (0 : ℝ)..1, w2_p r * r ^ (2 * 3)) +
      a ^ 4 * (∫ r in (0 : ℝ)..1, w2_p r * r ^ (2 * 4)) +
      a ^ 5 * (∫ r in (0 : ℝ)..1, w2_p r * r ^ (2 * 5)) := by linarith
  have hm_w := mul_le_mul_of_nonneg_left hw_sum hw_nn
  linarith

private lemma half2_bound {R q : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) :
    ((1 - R ^ 2) / R ^ 2) * ∫ r in (0 : ℝ)..1,
        (D1 q r * (gFn (Z1 R q r) - 1 + gpFn (Z1 R q r) * (Y1 R q r - Z1 R q r)) +
         D2 q r * (gFn (Z2 R q r) - 1 + gpFn (Z2 R q r) * (Y2 R q r - Z2 R q r))) /
          (1 - r ^ 2 * R ^ 2) ^ 2 ≤ RHSVal R q := by
  have hq1_lt : q < 1 := by linarith
  let a : ℝ := R ^ 2
  let t : ℝ := Real.sqrt q
  have ha0 : 0 ≤ a := sq_nonneg R
  have ha1 : a ≤ 1 := by dsimp only [a]; nlinarith only [hR0, hR1]
  have ht0 : 0 < t := Real.sqrt_pos.mpr hq0
  have ht_sq : t ^ 2 = q := Real.sq_sqrt hq0.le
  have ht_le : t ≤ 5 / 7 := by nlinarith only [ht0, ht_sq, hq1]
  let u : ℝ := (7 / 5 : ℝ) * t
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have hu1 : u ≤ 1 := by dsimp only [u]; linarith
  have htu : (5 / 7 : ℝ) * u = t := by dsimp only [u]; ring
  let U : ℝ := 4 * a * (1 - q) / (1 - a + 2 * t) ^ 2
  let γ : ℝ := (1 / 2 : ℝ) * (U / (1 + U))
  let rhs_lb : ℝ := ((593 / 1000 : ℝ) + (93 / 1000 : ℝ) * a ^ 1 + (4 / 125 : ℝ) * a ^ 2 +
      (3 / 200 : ℝ) * a ^ 3 + (1 / 125 : ℝ) * a ^ 4 + (1 / 200 : ℝ) * a ^ 5) +
    (1 - 2 * q) ^ 2 *
      ((3 / 100 : ℝ) + (3 / 250 : ℝ) * a ^ 1 + (1 / 200 : ℝ) * a ^ 2 +
        (3 / 1000 : ℝ) * a ^ 3 + (1 / 1000 : ℝ) * a ^ 4 + (1 / 1000 : ℝ) * a ^ 5)
  have hpoly : 0 ≤ 3 * ((1 - a + 2 * t) ^ 2 + 2 * a * (1 - q)) * rhs_lb -
      ((1 - a + 2 * t) ^ 2 + 4 * a * (1 - q)) * (1 + t - 1 / 2 * q - 1 / 8 * t ^ 4) := by
    have h := half2_poly_nonneg a u ha0 ha1 hu0 hu1
    rw [htu, ht_sq] at h
    exact h
  have hS_le : SVal q ≤ 1 + t - 1 / 2 * q - 1 / 8 * t ^ 4 := by
    unfold SVal
    have h1 : Real.sqrt (1 - q) ≤ 1 - 1 / 2 * q - 1 / 8 * q ^ 2 := by
      have hnn : 0 ≤ 1 - 1 / 2 * q - 1 / 8 * q ^ 2 := by nlinarith only [hq0, hq1]
      have hsq : 1 - q ≤ (1 - 1 / 2 * q - 1 / 8 * q ^ 2) ^ 2 := by
        have : (1 - 1 / 2 * q - 1 / 8 * q ^ 2) ^ 2 - (1 - q) = q ^ 3 * (8 + q) / 64 := by ring
        have : 0 ≤ q ^ 3 * (8 + q) / 64 := by positivity
        linarith
      rw [← Real.sqrt_sq hnn]; exact Real.sqrt_le_sqrt hsq
    have ht4 : t ^ 4 = q ^ 2 := by linear_combination (t ^ 2 + q) * ht_sq
    have ht_eq : Real.sqrt q = t := rfl
    linarith [h1, ht4, ht_eq]
  have hd1_pos : 0 < 1 - a + 2 * t := by linarith
  have hden1 : 0 < (1 - a + 2 * t) ^ 2 := sq_pos_of_pos hd1_pos
  have hden2 : 0 < (1 - a + 2 * t) ^ 2 + 4 * a * (1 - q) := by
    have : 0 ≤ 1 - q := by linarith
    positivity
  have h1mγ : 1 - γ = ((1 - a + 2 * t) ^ 2 + 2 * a * (1 - q)) /
      ((1 - a + 2 * t) ^ 2 + 4 * a * (1 - q)) := by
    dsimp only [γ, U]
    have h1U : 1 + 4 * a * (1 - q) / (1 - a + 2 * t) ^ 2 =
        ((1 - a + 2 * t) ^ 2 + 4 * a * (1 - q)) / (1 - a + 2 * t) ^ 2 := by
      rw [eq_div_iff hden1.ne', add_mul, one_mul, div_mul_cancel₀ _ hden1.ne']
    have hfrac : (4 * a * (1 - q) / (1 - a + 2 * t) ^ 2) /
        (((1 - a + 2 * t) ^ 2 + 4 * a * (1 - q)) / (1 - a + 2 * t) ^ 2) =
        4 * a * (1 - q) / ((1 - a + 2 * t) ^ 2 + 4 * a * (1 - q)) := by
      have hden_frac : ((1 - a + 2 * t) ^ 2 + 4 * a * (1 - q)) / (1 - a + 2 * t) ^ 2 ≠ 0 :=
        div_ne_zero hden2.ne' hden1.ne'
      rw [div_eq_div_iff hden_frac hden2.ne']
      ring
    rw [h1U, hfrac, eq_div_iff hden2.ne', sub_mul, one_mul]
    rw [mul_assoc (1 / 2 : ℝ), div_mul_cancel₀ _ hden2.ne']
    ring
  have h1mγ_nn : 0 ≤ 1 - γ := by
    rw [h1mγ]
    have : 0 ≤ 1 - q := by linarith
    positivity
  have hS3_le : SVal q / 3 ≤ (1 - γ) * RHSVal R q := by
    have hrhs_ge : rhs_lb ≤ RHSVal R q := RHS_poly_lower_bound hR0.le hR1 hq0 hq1
    have h1 : (1 + t - 1 / 2 * q - 1 / 8 * t ^ 4) / 3 ≤ (1 - γ) * rhs_lb := by
      rw [h1mγ]
      rw [show ((1 - a + 2 * t) ^ 2 + 2 * a * (1 - q)) / ((1 - a + 2 * t) ^ 2 + 4 * a * (1 - q)) * rhs_lb =
          (((1 - a + 2 * t) ^ 2 + 2 * a * (1 - q)) * rhs_lb) / ((1 - a + 2 * t) ^ 2 + 4 * a * (1 - q)) by ring]
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hden2]
      have hrearr : ((1 - a + 2 * t) ^ 2 + 2 * a * (1 - q)) * rhs_lb * 3 -
          (1 + t - 1 / 2 * q - 1 / 8 * t ^ 4) * ((1 - a + 2 * t) ^ 2 + 4 * a * (1 - q)) =
          3 * ((1 - a + 2 * t) ^ 2 + 2 * a * (1 - q)) * rhs_lb -
          ((1 - a + 2 * t) ^ 2 + 4 * a * (1 - q)) * (1 + t - 1 / 2 * q - 1 / 8 * t ^ 4) := by ring
      linarith [hpoly, hrearr]
    have h2 : (1 - γ) * rhs_lb ≤ (1 - γ) * RHSVal R q := mul_le_mul_of_nonneg_left hrhs_ge h1mγ_nn
    linarith
  have hpA := pA_bound hR0 hR1 hq0 hq1
  have hpB := pB_bound hR0 hR1 hq0 hq1
  -- Split integral into pA + pB
  have hω_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - r ^ 2 * R ^ 2 :=
    fun r hr => one_sub_sq_mul_sq_pos hR0.le hR1 hr.1 hr.2
  have hi_A : IntervalIntegrable
      (fun r => (D1 q r * (Y1 R q r * gpFn (Z1 R q r)) + D2 q r * (Y2 R q r * gpFn (Z2 R q r))) /
        (1 - r ^ 2 * R ^ 2) ^ 2) volume 0 1 := by
    let w : ℝ → ℝ := fun r => q / D1 q r + (1 - q) / D2 q r
    have hw_cont : ContinuousOn w (Set.Icc 0 1) := by
      dsimp only [w]
      exact (continuousOn_const.div (D1_continuousOn hq0) (fun r hr => (D1_pos hq0 hr.1 hr.2).ne')).add
        (continuousOn_const.div (D2_continuousOn hq1_lt) (fun r hr => (D2_pos hq1_lt hr.1 hr.2).ne'))
    have hcont_r6 : ContinuousOn (fun r => 4 * R ^ 2 * (1 - R ^ 2) ^ 2 * (r ^ 6 * w r / (1 - r ^ 2 * R ^ 2) ^ 4)) (Set.Icc 0 1) := by
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.div ((continuousOn_pow 6).mul hw_cont)
      · exact (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).pow 4
      · intro r hr; exact (pow_pos (hω_pos r hr) 4).ne'
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    apply Integrable.mono' (hcont_r6.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    · have hmZ1 : AEStronglyMeasurable (fun r => gpFn (Z1 R q r)) (volume.restrict (Set.Ioc 0 1)) :=
        (gpFn_measurable.comp_aemeasurable (((Z1_continuousOn hR0.le hR1 hq0).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc).aemeasurable).aestronglyMeasurable
      have hmZ2 : AEStronglyMeasurable (fun r => gpFn (Z2 R q r)) (volume.restrict (Set.Ioc 0 1)) :=
        (gpFn_measurable.comp_aemeasurable (((Z2_continuousOn hR0.le hR1 hq1_lt).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc).aemeasurable).aestronglyMeasurable
      have hmD1 := ((D1_continuousOn hq0).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmD2 := ((D2_continuousOn hq1_lt).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmY1 := ((Y1_continuousOn hR0.le hR1 hq0).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmY2 := ((Y2_continuousOn hR0.le hR1 hq1_lt).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmDen : AEStronglyMeasurable (fun r : ℝ => (1 - r ^ 2 * R ^ 2) ^ 2) (volume.restrict (Set.Ioc 0 1)) :=
        (by fun_prop : Continuous fun r : ℝ => (1 - r ^ 2 * R ^ 2) ^ 2).aestronglyMeasurable
      exact (((hmD1.mul (hmY1.mul hmZ1)).add (hmD2.mul (hmY2.mul hmZ2))).aemeasurable.div hmDen.aemeasurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr' := Set.Ioc_subset_Icc_self hr
      have hω := hω_pos r hr'
      have hD1 := D1_pos hq0 hr'.1 hr'.2
      have hD2 := D2_pos hq1_lt hr'.1 hr'.2
      have hnn : 0 ≤ (D1 q r * (Y1 R q r * gpFn (Z1 R q r)) + D2 q r * (Y2 R q r * gpFn (Z2 R q r))) /
          (1 - r ^ 2 * R ^ 2) ^ 2 := by
        have := Y1_nonneg (R := R) (r := r) hq0.le; have := Y2_nonneg (R := R) (r := r) hq1_lt.le
        have := gpFn_nonneg (Z1_nonneg (R := R) (r := r) hq1_lt.le)
        have := gpFn_nonneg (Z2_nonneg (R := R) (r := r) hq0.le)
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have h1 : D1 q r * (Y1 R q r * gpFn (Z1 R q r)) ≤ D1 q r * Y1 R q r := by
        have h := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (gpFn_le_one (Z1_nonneg (R := R) (r := r) hq1_lt.le))
            (Y1_nonneg (R := R) (r := r) hq0.le)) hD1.le
        linarith
      have h2 : D2 q r * (Y2 R q r * gpFn (Z2 R q r)) ≤ D2 q r * Y2 R q r := by
        have h := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (gpFn_le_one (Z2_nonneg (R := R) (r := r) hq0.le))
            (Y2_nonneg (R := R) (r := r) hq1_lt.le)) hD2.le
        linarith
      have heq : (D1 q r * Y1 R q r + D2 q r * Y2 R q r) / (1 - r ^ 2 * R ^ 2) ^ 2 =
          4 * R ^ 2 * (1 - R ^ 2) ^ 2 * (r ^ 6 * w r / (1 - r ^ 2 * R ^ 2) ^ 4) := by
        unfold Y1 Y2; dsimp only [w]
        set ω := 1 - r ^ 2 * R ^ 2
        have hω_ne : ω ≠ 0 := hω.ne'
        field_simp [hω_ne, hD1.ne', hD2.ne']
      rw [← heq]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have hi_B : IntervalIntegrable
      (fun r => (D1 q r * (gFn (Z1 R q r) - 1 - Z1 R q r * gpFn (Z1 R q r)) +
        D2 q r * (gFn (Z2 R q r) - 1 - Z2 R q r * gpFn (Z2 R q r))) / (1 - r ^ 2 * R ^ 2) ^ 2)
      volume 0 1 := by
    have hi_g : IntervalIntegrable
        (fun r => (D1 q r * (gFn (Z1 R q r) - 1) + D2 q r * (gFn (Z2 R q r) - 1)) / (1 - r ^ 2 * R ^ 2) ^ 2)
        volume 0 1 := by
      have hc1 := gFn_continuousOn.comp (Z1_continuousOn hR0.le hR1 hq0) (fun r _ => Z1_nonneg hq1_lt.le)
      have hc2 := gFn_continuousOn.comp (Z2_continuousOn hR0.le hR1 hq1_lt) (fun r _ => Z2_nonneg hq0.le)
      have hc : ContinuousOn
          (fun r => (D1 q r * (gFn (Z1 R q r) - 1) + D2 q r * (gFn (Z2 R q r) - 1)) / (1 - r ^ 2 * R ^ 2) ^ 2)
          (Set.Icc 0 1) := by
        apply ContinuousOn.div
        · exact ((D1_continuousOn hq0).mul (hc1.sub continuousOn_const)).add
            ((D2_continuousOn hq1_lt).mul (hc2.sub continuousOn_const))
        · exact (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).pow 2
        · intro r hr; exact (sq_pos_of_pos (hω_pos r hr)).ne'
      exact hc.intervalIntegrable_of_Icc (by norm_num)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    apply Integrable.mono' ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hi_g)
    · have hmZ1c := ((Z1_continuousOn hR0.le hR1 hq0).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmZ2c := ((Z2_continuousOn hR0.le hR1 hq1_lt).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmg1 := ((gFn_continuousOn.comp (Z1_continuousOn hR0.le hR1 hq0) (fun r _ => Z1_nonneg hq1_lt.le)).mono
        Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmg2 := ((gFn_continuousOn.comp (Z2_continuousOn hR0.le hR1 hq1_lt) (fun r _ => Z2_nonneg hq0.le)).mono
        Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmgp1 := (gpFn_measurable.comp_aemeasurable hmZ1c.aemeasurable).aestronglyMeasurable
      have hmgp2 := (gpFn_measurable.comp_aemeasurable hmZ2c.aemeasurable).aestronglyMeasurable
      have hmD1 := ((D1_continuousOn hq0).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmD2 := ((D2_continuousOn hq1_lt).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmDen : AEStronglyMeasurable (fun r : ℝ => (1 - r ^ 2 * R ^ 2) ^ 2) (volume.restrict (Set.Ioc 0 1)) :=
        (by fun_prop : Continuous fun r : ℝ => (1 - r ^ 2 * R ^ 2) ^ 2).aestronglyMeasurable
      exact (((hmD1.mul ((hmg1.sub aestronglyMeasurable_const).sub (hmZ1c.mul hmgp1))).add
        (hmD2.mul ((hmg2.sub aestronglyMeasurable_const).sub (hmZ2c.mul hmgp2)))).aemeasurable.div hmDen.aemeasurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr' := Set.Ioc_subset_Icc_self hr
      have hD1 := D1_pos hq0 hr'.1 hr'.2
      have hD2 := D2_pos hq1_lt hr'.1 hr'.2
      have hnn_t : ∀ z : ℝ, 0 ≤ z → 0 ≤ gFn z - 1 - z * gpFn z := by
        intro z hz
        have h := gFn_tangent hz le_rfl
        have h0 : gFn 0 = 1 := by simp [gFn]
        linarith
      have hnn : 0 ≤ (D1 q r * (gFn (Z1 R q r) - 1 - Z1 R q r * gpFn (Z1 R q r)) +
          D2 q r * (gFn (Z2 R q r) - 1 - Z2 R q r * gpFn (Z2 R q r))) / (1 - r ^ 2 * R ^ 2) ^ 2 := by
        have := hnn_t _ (Z1_nonneg (R := R) (r := r) hq1_lt.le)
        have := hnn_t _ (Z2_nonneg (R := R) (r := r) hq0.le)
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have h1 : 0 ≤ D1 q r * (Z1 R q r * gpFn (Z1 R q r)) :=
        mul_nonneg hD1.le (mul_nonneg (Z1_nonneg hq1_lt.le) (gpFn_nonneg (Z1_nonneg hq1_lt.le)))
      have h2 : 0 ≤ D2 q r * (Z2 R q r * gpFn (Z2 R q r)) :=
        mul_nonneg hD2.le (mul_nonneg (Z2_nonneg hq0.le) (gpFn_nonneg (Z2_nonneg hq0.le)))
      rw [mul_sub, mul_sub]
      linarith
  have hsplit : ∫ r in (0 : ℝ)..1,
        (D1 q r * (gFn (Z1 R q r) - 1 + gpFn (Z1 R q r) * (Y1 R q r - Z1 R q r)) +
         D2 q r * (gFn (Z2 R q r) - 1 + gpFn (Z2 R q r) * (Y2 R q r - Z2 R q r))) /
          (1 - r ^ 2 * R ^ 2) ^ 2 =
      (∫ r in (0 : ℝ)..1,
        (D1 q r * (Y1 R q r * gpFn (Z1 R q r)) + D2 q r * (Y2 R q r * gpFn (Z2 R q r))) /
          (1 - r ^ 2 * R ^ 2) ^ 2) +
      (∫ r in (0 : ℝ)..1,
        (D1 q r * (gFn (Z1 R q r) - 1 - Z1 R q r * gpFn (Z1 R q r)) +
         D2 q r * (gFn (Z2 R q r) - 1 - Z2 R q r * gpFn (Z2 R q r))) /
          (1 - r ^ 2 * R ^ 2) ^ 2) := by
    rw [← intervalIntegral.integral_add hi_A hi_B]
    apply intervalIntegral.integral_congr
    intro r _; ring
  rw [hsplit, mul_add]
  have hB' : ((1 - R ^ 2) / R ^ 2) * ∫ r in (0 : ℝ)..1,
      (D1 q r * (gFn (Z1 R q r) - 1 - Z1 R q r * gpFn (Z1 R q r)) +
       D2 q r * (gFn (Z2 R q r) - 1 - Z2 R q r * gpFn (Z2 R q r))) /
        (1 - r ^ 2 * R ^ 2) ^ 2 ≤ γ * RHSVal R q := hpB
  have hsum_rhs : (1 - γ) * RHSVal R q + γ * RHSVal R q = RHSVal R q := by ring
  linarith [hpA, hB', hS3_le, hsum_rhs]

/-! ### Section 8: Final assembly -/

private lemma canonical_radial_ineq {R p q : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) :
    (1 - R ^ 2) * ∫ r in (0 : ℝ)..1,
        (D1 q r * gFn ((1 - p) * Y1 R q r + p * Z1 R q r) +
         D2 q r * gFn ((1 - p) * Y2 R q r + p * Z2 R q r)) / (1 - r ^ 2 * R ^ 2) ^ 2 ≤
      ∫ r in (0 : ℝ)..1, (D1 q r + D2 q r) := by
  have hq1_lt : q < 1 := by linarith
  have hω_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - r ^ 2 * R ^ 2 :=
    fun r hr => one_sub_sq_mul_sq_pos hR0.le hR1 hr.1 hr.2
  have hU1_nn : ∀ r : ℝ, 0 ≤ (1 - p) * Y1 R q r + p * Z1 R q r := fun r =>
    add_nonneg (mul_nonneg (sub_nonneg.mpr hp1) (Y1_nonneg hq0.le))
      (mul_nonneg hp0 (Z1_nonneg hq1_lt.le))
  have hU2_nn : ∀ r : ℝ, 0 ≤ (1 - p) * Y2 R q r + p * Z2 R q r := fun r =>
    add_nonneg (mul_nonneg (sub_nonneg.mpr hp1) (Y2_nonneg hq1_lt.le))
      (mul_nonneg hp0 (Z2_nonneg hq0.le))
  have hY1_cont : ContinuousOn (Y1 R q) (Set.Icc 0 1) := Y1_continuousOn hR0.le hR1 hq0
  have hY2_cont : ContinuousOn (Y2 R q) (Set.Icc 0 1) := Y2_continuousOn hR0.le hR1 hq1_lt
  have hU1_cont : ContinuousOn (fun r => (1 - p) * Y1 R q r + p * Z1 R q r) (Set.Icc 0 1) :=
    (continuousOn_const.mul hY1_cont).add (continuousOn_const.mul (Z1_continuousOn hR0.le hR1 hq0))
  have hU2_cont : ContinuousOn (fun r => (1 - p) * Y2 R q r + p * Z2 R q r) (Set.Icc 0 1) :=
    (continuousOn_const.mul hY2_cont).add (continuousOn_const.mul (Z2_continuousOn hR0.le hR1 hq1_lt))
  have hgU1_cont : ContinuousOn (fun r => gFn ((1 - p) * Y1 R q r + p * Z1 R q r)) (Set.Icc 0 1) :=
    gFn_continuousOn.comp hU1_cont (fun r _ => hU1_nn r)
  have hgU2_cont : ContinuousOn (fun r => gFn ((1 - p) * Y2 R q r + p * Z2 R q r)) (Set.Icc 0 1) :=
    gFn_continuousOn.comp hU2_cont (fun r _ => hU2_nn r)
  have hi_diff : IntervalIntegrable
      (fun r => (D1 q r * (gFn ((1 - p) * Y1 R q r + p * Z1 R q r) - 1) +
        D2 q r * (gFn ((1 - p) * Y2 R q r + p * Z2 R q r) - 1)) / (1 - r ^ 2 * R ^ 2) ^ 2) volume 0 1 := by
    have hc : ContinuousOn
        (fun r => (D1 q r * (gFn ((1 - p) * Y1 R q r + p * Z1 R q r) - 1) +
          D2 q r * (gFn ((1 - p) * Y2 R q r + p * Z2 R q r) - 1)) / (1 - r ^ 2 * R ^ 2) ^ 2) (Set.Icc 0 1) := by
      apply ContinuousOn.div
      · exact ((D1_continuousOn hq0).mul (hgU1_cont.sub continuousOn_const)).add
          ((D2_continuousOn hq1_lt).mul (hgU2_cont.sub continuousOn_const))
      · exact (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).pow 2
      · intro r hr; exact (sq_pos_of_pos (hω_pos r hr)).ne'
    exact hc.intervalIntegrable_of_Icc (by norm_num)
  have hi_base : IntervalIntegrable (fun r => (D1 q r + D2 q r) / (1 - r ^ 2 * R ^ 2) ^ 2) volume 0 1 := by
    have hc : ContinuousOn (fun r => (D1 q r + D2 q r) / (1 - r ^ 2 * R ^ 2) ^ 2) (Set.Icc 0 1) := by
      apply ContinuousOn.div ((D1_continuousOn hq0).add (D2_continuousOn hq1_lt))
      · exact (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).pow 2
      · intro r hr; exact (sq_pos_of_pos (hω_pos r hr)).ne'
    exact hc.intervalIntegrable_of_Icc (by norm_num)
  have hi_D : IntervalIntegrable (fun r => D1 q r + D2 q r) volume 0 1 :=
    ((D1_continuousOn hq0).add (D2_continuousOn hq1_lt)).intervalIntegrable_of_Icc (by norm_num)
  have hdecomp : (1 - R ^ 2) * (∫ r in (0 : ℝ)..1,
        (D1 q r * gFn ((1 - p) * Y1 R q r + p * Z1 R q r) +
         D2 q r * gFn ((1 - p) * Y2 R q r + p * Z2 R q r)) / (1 - r ^ 2 * R ^ 2) ^ 2) -
      (∫ r in (0 : ℝ)..1, (D1 q r + D2 q r)) =
      (1 - R ^ 2) * (∫ r in (0 : ℝ)..1,
        (D1 q r * (gFn ((1 - p) * Y1 R q r + p * Z1 R q r) - 1) +
         D2 q r * (gFn ((1 - p) * Y2 R q r + p * Z2 R q r) - 1)) / (1 - r ^ 2 * R ^ 2) ^ 2) +
      (∫ r in (0 : ℝ)..1, (D1 q r + D2 q r) * ((1 - R ^ 2) / (1 - r ^ 2 * R ^ 2) ^ 2 - 1)) := by
    have h1 : ∫ r in (0 : ℝ)..1,
          (D1 q r * gFn ((1 - p) * Y1 R q r + p * Z1 R q r) +
           D2 q r * gFn ((1 - p) * Y2 R q r + p * Z2 R q r)) / (1 - r ^ 2 * R ^ 2) ^ 2 =
        (∫ r in (0 : ℝ)..1,
          (D1 q r * (gFn ((1 - p) * Y1 R q r + p * Z1 R q r) - 1) +
           D2 q r * (gFn ((1 - p) * Y2 R q r + p * Z2 R q r) - 1)) / (1 - r ^ 2 * R ^ 2) ^ 2) +
        (∫ r in (0 : ℝ)..1, (D1 q r + D2 q r) / (1 - r ^ 2 * R ^ 2) ^ 2) := by
      rw [← intervalIntegral.integral_add hi_diff hi_base]
      apply intervalIntegral.integral_congr; intro r _; ring
    have h2 : (1 - R ^ 2) * (∫ r in (0 : ℝ)..1, (D1 q r + D2 q r) / (1 - r ^ 2 * R ^ 2) ^ 2) -
        (∫ r in (0 : ℝ)..1, (D1 q r + D2 q r)) =
        ∫ r in (0 : ℝ)..1, (D1 q r + D2 q r) * ((1 - R ^ 2) / (1 - r ^ 2 * R ^ 2) ^ 2 - 1) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hi_base.const_mul _) hi_D]
      apply intervalIntegral.integral_congr; intro r _; ring
    rw [h1]; linarith
  rw [first_ibp_identity hR0.le hR1 hq0 hq1_lt] at hdecomp
  -- Convex combination of Half 1 and Half 2 via gFn_tangent
  have h1 := half1_bound hR0 hR1 hq0 hq1
  have h2 := half2_bound hR0 hR1 hq0 hq1
  let f1 : ℝ → ℝ := fun r =>
    (D1 q r * (gFn (Z1 R q r) - 1) + D2 q r * (gFn (Z2 R q r) - 1)) / (1 - r ^ 2 * R ^ 2) ^ 2
  let f2 : ℝ → ℝ := fun r =>
    (D1 q r * (gFn (Z1 R q r) - 1 + gpFn (Z1 R q r) * (Y1 R q r - Z1 R q r)) +
     D2 q r * (gFn (Z2 R q r) - 1 + gpFn (Z2 R q r) * (Y2 R q r - Z2 R q r))) / (1 - r ^ 2 * R ^ 2) ^ 2
  have hpt_tan : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      (D1 q r * (gFn ((1 - p) * Y1 R q r + p * Z1 R q r) - 1) +
       D2 q r * (gFn ((1 - p) * Y2 R q r + p * Z2 R q r) - 1)) / (1 - r ^ 2 * R ^ 2) ^ 2 ≤
      p * f1 r + (1 - p) * f2 r := by
    intro r hr
    have hD1 := D1_pos hq0 hr.1 hr.2
    have hD2 := D2_pos hq1_lt hr.1 hr.2
    have ht1 := gFn_tangent (Z1_nonneg (R := R) (r := r) hq1_lt.le) (hU1_nn r)
    have ht2 := gFn_tangent (Z2_nonneg (R := R) (r := r) hq0.le) (hU2_nn r)
    have he1 : gFn (Z1 R q r) + gpFn (Z1 R q r) * ((1 - p) * Y1 R q r + p * Z1 R q r - Z1 R q r) - 1 =
        p * (gFn (Z1 R q r) - 1) + (1 - p) * (gFn (Z1 R q r) - 1 + gpFn (Z1 R q r) * (Y1 R q r - Z1 R q r)) := by ring
    have he2 : gFn (Z2 R q r) + gpFn (Z2 R q r) * ((1 - p) * Y2 R q r + p * Z2 R q r - Z2 R q r) - 1 =
        p * (gFn (Z2 R q r) - 1) + (1 - p) * (gFn (Z2 R q r) - 1 + gpFn (Z2 R q r) * (Y2 R q r - Z2 R q r)) := by ring
    have hnum : D1 q r * (gFn ((1 - p) * Y1 R q r + p * Z1 R q r) - 1) +
        D2 q r * (gFn ((1 - p) * Y2 R q r + p * Z2 R q r) - 1) ≤
        p * (D1 q r * (gFn (Z1 R q r) - 1) + D2 q r * (gFn (Z2 R q r) - 1)) +
        (1 - p) * (D1 q r * (gFn (Z1 R q r) - 1 + gpFn (Z1 R q r) * (Y1 R q r - Z1 R q r)) +
          D2 q r * (gFn (Z2 R q r) - 1 + gpFn (Z2 R q r) * (Y2 R q r - Z2 R q r))) := by
      have hm1 := mul_le_mul_of_nonneg_left
        (show gFn ((1 - p) * Y1 R q r + p * Z1 R q r) - 1 ≤
          p * (gFn (Z1 R q r) - 1) + (1 - p) * (gFn (Z1 R q r) - 1 + gpFn (Z1 R q r) * (Y1 R q r - Z1 R q r)) by
            linarith [ht1, he1]) hD1.le
      have hm2 := mul_le_mul_of_nonneg_left
        (show gFn ((1 - p) * Y2 R q r + p * Z2 R q r) - 1 ≤
          p * (gFn (Z2 R q r) - 1) + (1 - p) * (gFn (Z2 R q r) - 1 + gpFn (Z2 R q r) * (Y2 R q r - Z2 R q r)) by
            linarith [ht2, he2]) hD2.le
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg (1 - r ^ 2 * R ^ 2))
    dsimp only [f1, f2]
    linarith [show (p * (D1 q r * (gFn (Z1 R q r) - 1) + D2 q r * (gFn (Z2 R q r) - 1)) +
        (1 - p) * (D1 q r * (gFn (Z1 R q r) - 1 + gpFn (Z1 R q r) * (Y1 R q r - Z1 R q r)) +
          D2 q r * (gFn (Z2 R q r) - 1 + gpFn (Z2 R q r) * (Y2 R q r - Z2 R q r)))) / (1 - r ^ 2 * R ^ 2) ^ 2 =
      p * ((D1 q r * (gFn (Z1 R q r) - 1) + D2 q r * (gFn (Z2 R q r) - 1)) / (1 - r ^ 2 * R ^ 2) ^ 2) +
      (1 - p) * ((D1 q r * (gFn (Z1 R q r) - 1 + gpFn (Z1 R q r) * (Y1 R q r - Z1 R q r)) +
        D2 q r * (gFn (Z2 R q r) - 1 + gpFn (Z2 R q r) * (Y2 R q r - Z2 R q r))) / (1 - r ^ 2 * R ^ 2) ^ 2) by ring]
  have hi_f1 : IntervalIntegrable f1 volume 0 1 := by
    have hc1 := gFn_continuousOn.comp (Z1_continuousOn hR0.le hR1 hq0) (fun r _ => Z1_nonneg hq1_lt.le)
    have hc2 := gFn_continuousOn.comp (Z2_continuousOn hR0.le hR1 hq1_lt) (fun r _ => Z2_nonneg hq0.le)
    have hc : ContinuousOn f1 (Set.Icc 0 1) := by
      dsimp only [f1]
      apply ContinuousOn.div
      · exact ((D1_continuousOn hq0).mul (hc1.sub continuousOn_const)).add
          ((D2_continuousOn hq1_lt).mul (hc2.sub continuousOn_const))
      · exact (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).pow 2
      · intro r hr; exact (sq_pos_of_pos (hω_pos r hr)).ne'
    exact hc.intervalIntegrable_of_Icc (by norm_num)
  have hi_f2 : IntervalIntegrable f2 volume 0 1 := by
    have hc_dom : ContinuousOn
        (fun r => (D1 q r * (gFn (Z1 R q r) - 1) + D2 q r * (gFn (Z2 R q r) - 1) +
          D1 q r * Y1 R q r + D2 q r * Y2 R q r) / (1 - r ^ 2 * R ^ 2) ^ 2) (Set.Icc 0 1) := by
      have hc1 := gFn_continuousOn.comp (Z1_continuousOn hR0.le hR1 hq0) (fun r _ => Z1_nonneg hq1_lt.le)
      have hc2 := gFn_continuousOn.comp (Z2_continuousOn hR0.le hR1 hq1_lt) (fun r _ => Z2_nonneg hq0.le)
      apply ContinuousOn.div
      · exact ((((D1_continuousOn hq0).mul (hc1.sub continuousOn_const)).add
          ((D2_continuousOn hq1_lt).mul (hc2.sub continuousOn_const))).add
          ((D1_continuousOn hq0).mul hY1_cont)).add ((D2_continuousOn hq1_lt).mul hY2_cont)
      · exact (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).pow 2
      · intro r hr; exact (sq_pos_of_pos (hω_pos r hr)).ne'
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    apply Integrable.mono' (hc_dom.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    · have hmZ1c := ((Z1_continuousOn hR0.le hR1 hq0).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmZ2c := ((Z2_continuousOn hR0.le hR1 hq1_lt).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmY1c := (hY1_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmY2c := (hY2_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmg1 := ((gFn_continuousOn.comp (Z1_continuousOn hR0.le hR1 hq0) (fun r _ => Z1_nonneg hq1_lt.le)).mono
        Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmg2 := ((gFn_continuousOn.comp (Z2_continuousOn hR0.le hR1 hq1_lt) (fun r _ => Z2_nonneg hq0.le)).mono
        Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmgp1 := (gpFn_measurable.comp_aemeasurable hmZ1c.aemeasurable).aestronglyMeasurable
      have hmgp2 := (gpFn_measurable.comp_aemeasurable hmZ2c.aemeasurable).aestronglyMeasurable
      have hmD1 := ((D1_continuousOn hq0).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmD2 := ((D2_continuousOn hq1_lt).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hmDen : AEStronglyMeasurable (fun r : ℝ => (1 - r ^ 2 * R ^ 2) ^ 2) (volume.restrict (Set.Ioc 0 1)) :=
        (by fun_prop : Continuous fun r : ℝ => (1 - r ^ 2 * R ^ 2) ^ 2).aestronglyMeasurable
      dsimp only [f2]
      exact (((hmD1.mul ((hmg1.sub aestronglyMeasurable_const).add (hmgp1.mul (hmY1c.sub hmZ1c)))).add
        (hmD2.mul ((hmg2.sub aestronglyMeasurable_const).add (hmgp2.mul (hmY2c.sub hmZ2c))))).aemeasurable.div hmDen.aemeasurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr' := Set.Ioc_subset_Icc_self hr
      have hD1 := D1_pos hq0 hr'.1 hr'.2
      have hD2 := D2_pos hq1_lt hr'.1 hr'.2
      have hnn_t : ∀ z y : ℝ, 0 ≤ z → 0 ≤ y → 0 ≤ gFn z - 1 + gpFn z * (y - z) := by
        intro z y hz hy
        have h := gFn_tangent hz le_rfl
        have h0 : gFn 0 = 1 := by simp [gFn]
        have := mul_nonneg (gpFn_nonneg hz) hy
        linarith
      have hnn : 0 ≤ f2 r := by
        dsimp only [f2]
        have := hnn_t _ _ (Z1_nonneg (R := R) (r := r) hq1_lt.le) (Y1_nonneg (R := R) (r := r) hq0.le)
        have := hnn_t _ _ (Z2_nonneg (R := R) (r := r) hq0.le) (Y2_nonneg (R := R) (r := r) hq1_lt.le)
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      dsimp only [f2]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have hgp1_le := gpFn_le_one (Z1_nonneg (R := R) (r := r) hq1_lt.le)
      have hgp2_le := gpFn_le_one (Z2_nonneg (R := R) (r := r) hq0.le)
      have hgp1_nn := gpFn_nonneg (Z1_nonneg (R := R) (r := r) hq1_lt.le)
      have hgp2_nn := gpFn_nonneg (Z2_nonneg (R := R) (r := r) hq0.le)
      have hY1_nn := Y1_nonneg (R := R) (q := q) (r := r) hq0.le
      have hY2_nn := Y2_nonneg (R := R) (q := q) (r := r) hq1_lt.le
      have hZ1_nn := Z1_nonneg (R := R) (q := q) (r := r) hq1_lt.le
      have hZ2_nn := Z2_nonneg (R := R) (q := q) (r := r) hq0.le
      have hm1 : D1 q r * (gpFn (Z1 R q r) * (Y1 R q r - Z1 R q r)) ≤ D1 q r * Y1 R q r := by
        have h1 : gpFn (Z1 R q r) * Y1 R q r ≤ 1 * Y1 R q r := mul_le_mul_of_nonneg_right hgp1_le hY1_nn
        have h2 : 0 ≤ gpFn (Z1 R q r) * Z1 R q r := mul_nonneg hgp1_nn hZ1_nn
        have h3 := mul_le_mul_of_nonneg_left
          (show gpFn (Z1 R q r) * (Y1 R q r - Z1 R q r) ≤ Y1 R q r by linarith) hD1.le
        linarith
      have hm2 : D2 q r * (gpFn (Z2 R q r) * (Y2 R q r - Z2 R q r)) ≤ D2 q r * Y2 R q r := by
        have h1 : gpFn (Z2 R q r) * Y2 R q r ≤ 1 * Y2 R q r := mul_le_mul_of_nonneg_right hgp2_le hY2_nn
        have h2 : 0 ≤ gpFn (Z2 R q r) * Z2 R q r := mul_nonneg hgp2_nn hZ2_nn
        have h3 := mul_le_mul_of_nonneg_left
          (show gpFn (Z2 R q r) * (Y2 R q r - Z2 R q r) ≤ Y2 R q r by linarith) hD2.le
        linarith
      linarith
  have hint_le : ∫ r in (0 : ℝ)..1,
        (D1 q r * (gFn ((1 - p) * Y1 R q r + p * Z1 R q r) - 1) +
         D2 q r * (gFn ((1 - p) * Y2 R q r + p * Z2 R q r) - 1)) / (1 - r ^ 2 * R ^ 2) ^ 2 ≤
      p * (∫ r in (0 : ℝ)..1, f1 r) + (1 - p) * (∫ r in (0 : ℝ)..1, f2 r) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi_f1.const_mul p) (hi_f2.const_mul (1 - p))]
    exact intervalIntegral.integral_mono_on (by norm_num) hi_diff
      ((hi_f1.const_mul p).add (hi_f2.const_mul (1 - p))) hpt_tan
  have h1R2 : 0 ≤ 1 - R ^ 2 := by nlinarith only [hR0, hR1]
  have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR0
  have hmul1 : (1 - R ^ 2) * ∫ r in (0 : ℝ)..1, f1 r ≤ R ^ 2 * RHSVal R q := by
    unfold L1True at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hR2_pos.le
    have hcancel : R ^ 2 * ((1 - R ^ 2) / R ^ 2 * ∫ r in (0 : ℝ)..1, f1 r) =
        (1 - R ^ 2) * ∫ r in (0 : ℝ)..1, f1 r := by field_simp [hR0.ne']
    linarith
  have hmul2 : (1 - R ^ 2) * ∫ r in (0 : ℝ)..1, f2 r ≤ R ^ 2 * RHSVal R q := by
    have hmul := mul_le_mul_of_nonneg_left h2 hR2_pos.le
    have hcancel : R ^ 2 * ((1 - R ^ 2) / R ^ 2 * ∫ r in (0 : ℝ)..1, f2 r) =
        (1 - R ^ 2) * ∫ r in (0 : ℝ)..1, f2 r := by field_simp [hR0.ne']
    linarith
  have hcomb : (1 - R ^ 2) * ∫ r in (0 : ℝ)..1,
        (D1 q r * (gFn ((1 - p) * Y1 R q r + p * Z1 R q r) - 1) +
         D2 q r * (gFn ((1 - p) * Y2 R q r + p * Z2 R q r) - 1)) / (1 - r ^ 2 * R ^ 2) ^ 2 ≤
      R ^ 2 * RHSVal R q := by
    have hstep := mul_le_mul_of_nonneg_left hint_le h1R2
    have hp_m1 := mul_le_mul_of_nonneg_left hmul1 hp0
    have hp_m2 := mul_le_mul_of_nonneg_left hmul2 (sub_nonneg.mpr hp1)
    linarith
  linarith [hdecomp, hcomb]

private lemma canonical_radial_ineq_symm {R p q : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    (1 - R ^ 2) * ∫ r in (0 : ℝ)..1,
        (D1 q r * gFn ((1 - p) * Y1 R q r + p * Z1 R q r) +
         D2 q r * gFn ((1 - p) * Y2 R q r + p * Z2 R q r)) / (1 - r ^ 2 * R ^ 2) ^ 2 ≤
      ∫ r in (0 : ℝ)..1, (D1 q r + D2 q r) := by
  by_cases hle : q ≤ 1 / 2
  · exact canonical_radial_ineq hR0 hR1 hp0 hp1 hq0 hle
  · push Not at hle
    have h1q0 : 0 < 1 - q := by linarith
    have h1q1 : 1 - q ≤ 1 / 2 := by linarith
    have h := canonical_radial_ineq hR0 hR1 hp0 hp1 h1q0 h1q1
    have hD1_sw : ∀ r, D1 (1 - q) r = D2 q r := fun _ => rfl
    have hD2_sw : ∀ r, D2 (1 - q) r = D1 q r := fun r => by unfold D1 D2; congr 1; ring
    have hY1_sw : ∀ r, Y1 R (1 - q) r = Y2 R q r := fun r => by unfold Y1 Y2; rw [hD1_sw r]
    have hY2_sw : ∀ r, Y2 R (1 - q) r = Y1 R q r := fun r => by unfold Y1 Y2; rw [hD2_sw r]; congr 1; ring
    have hZ1_sw : ∀ r, Z1 R (1 - q) r = Z2 R q r := fun r => by unfold Z1 Z2; rw [hD1_sw r]; congr 1; ring
    have hZ2_sw : ∀ r, Z2 R (1 - q) r = Z1 R q r := fun r => by unfold Z1 Z2; rw [hD2_sw r]
    have hL : (fun r => (D1 (1 - q) r * gFn ((1 - p) * Y1 R (1 - q) r + p * Z1 R (1 - q) r) +
        D2 (1 - q) r * gFn ((1 - p) * Y2 R (1 - q) r + p * Z2 R (1 - q) r)) / (1 - r ^ 2 * R ^ 2) ^ 2) =
        fun r => (D1 q r * gFn ((1 - p) * Y1 R q r + p * Z1 R q r) +
        D2 q r * gFn ((1 - p) * Y2 R q r + p * Z2 R q r)) / (1 - r ^ 2 * R ^ 2) ^ 2 := by
      funext r; rw [hD1_sw, hD2_sw, hY1_sw, hY2_sw, hZ1_sw, hZ2_sw]; ring
    have hR : (fun r => D1 (1 - q) r + D2 (1 - q) r) = fun r => D1 q r + D2 q r := by
      funext r; rw [hD1_sw, hD2_sw]; ring
    rw [hL, hR] at h
    exact h

private lemma inner_a_integral_le {R s r φ : ℝ}
    (hR0 : 0 ≤ R) (hR1 : R < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hcos : Real.cos φ ≠ 0) :
    ∫ a in (0 : ℝ)..(2 * π), FInt R s r a φ ≤
      (4 / (1 - r ^ 2 * R ^ 2) ^ 2) *
        (D1 (Real.cos φ ^ 2) r *
          gFn ((2 * r * R * (r ^ 2 * (1 - R ^ 2) * Real.cos s * Real.cos φ +
              (1 - r ^ 2) * Real.sin s * Real.sin φ)) ^ 2 /
            ((1 - r ^ 2 * R ^ 2) ^ 2 * D1 (Real.cos φ ^ 2) r ^ 2))) := by
  set ρ := r * R
  have hρ0 : 0 ≤ ρ := mul_nonneg hr0 hR0
  have hρ1 : ρ < 1 := by dsimp only [ρ]; nlinarith only [hr0, hr1, hR0, hR1]
  set c0 := -2 * ρ * Real.cos s * Real.cos φ
  set c1 := (1 + r ^ 2) * Real.cos s * Real.cos φ + (1 - r ^ 2) * Real.sin s * Real.sin φ
  set c2 := -(1 + r ^ 2) * Real.sin s * Real.cos φ + (1 - r ^ 2) * Real.cos s * Real.sin φ
  have hF_eq : ∀ a : ℝ, FInt R s r a φ =
      |c0 + c1 * Real.cos a + c2 * Real.sin a| / (1 + ρ ^ 2 - 2 * ρ * Real.cos a) ^ 2 := by
    intro a; unfold FInt; rw [Real.cos_add, Real.sin_add]; dsimp only [c0, c1, c2, ρ]; congr 1
    · congr 1; ring
    · ring
  simp_rw [hF_eq]
  have hsc_s := Real.sin_sq_add_cos_sq s
  have hsc_φ := Real.sin_sq_add_cos_sq φ
  have hD_sq_id : c1 ^ 2 + c2 ^ 2 - c0 ^ 2 =
      ((1 + r ^ 2) ^ 2 - 4 * ρ ^ 2 * Real.cos s ^ 2) * Real.cos φ ^ 2 + (1 - r ^ 2) ^ 2 * Real.sin φ ^ 2 := by
    dsimp only [c0, c1, c2]
    linear_combination ((1 + r ^ 2) ^ 2 * Real.cos φ ^ 2 + (1 - r ^ 2) ^ 2 * Real.sin φ ^ 2) * hsc_s
  have hcos_sq_pos : 0 < Real.cos φ ^ 2 := sq_pos_of_ne_zero hcos
  have hgt : c0 ^ 2 < c1 ^ 2 + c2 ^ 2 := by
    have h1 : 4 * ρ ^ 2 * Real.cos s ^ 2 ≤ 4 * r ^ 2 * R ^ 2 := by
      have hcs1 : Real.cos s ^ 2 ≤ 1 := by linarith [hsc_s, sq_nonneg (Real.sin s)]
      have hρ2 : ρ ^ 2 = r ^ 2 * R ^ 2 := by dsimp only [ρ]; ring
      rw [hρ2]
      have hmul := mul_le_mul_of_nonneg_left hcs1 (show 0 ≤ 4 * r ^ 2 * R ^ 2 by positivity)
      linarith
    have h2 : 0 < (1 + r ^ 2) ^ 2 - 4 * r ^ 2 * R ^ 2 := by
      have : (1 + r ^ 2) ^ 2 - 4 * r ^ 2 * R ^ 2 = (1 - r ^ 2) ^ 2 + 4 * r ^ 2 * (1 - R ^ 2) := by ring
      by_cases hr : r = 0
      · subst hr; norm_num
      · have hrp : 0 < r ^ 2 := sq_pos_of_ne_zero hr
        have h1R : 0 < 1 - R ^ 2 := by nlinarith only [hR0, hR1]
        have : 0 < 4 * r ^ 2 * (1 - R ^ 2) := by positivity
        linarith [sq_nonneg (1 - r ^ 2)]
    have h3 : 0 < ((1 + r ^ 2) ^ 2 - 4 * ρ ^ 2 * Real.cos s ^ 2) * Real.cos φ ^ 2 := by
      apply mul_pos _ hcos_sq_pos; linarith
    have h4 : 0 ≤ (1 - r ^ 2) ^ 2 * Real.sin φ ^ 2 := by positivity
    linarith [hD_sq_id]
  rw [poisson_mobius_integral hρ0 hρ1 hgt]
  set D := Real.sqrt (c1 ^ 2 + c2 ^ 2 - c0 ^ 2)
  set D0 := D1 (Real.cos φ ^ 2) r
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by linarith)
  have hD0_sq : D0 ^ 2 = (1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.cos φ ^ 2 := D1_sq (sq_nonneg _)
  have hD_le_D0 : D ≤ D0 := by
    apply Real.sqrt_le_sqrt
    rw [hD_sq_id]
    have hrew : (1 + r ^ 2) ^ 2 * Real.cos φ ^ 2 + (1 - r ^ 2) ^ 2 * Real.sin φ ^ 2 =
        (1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.cos φ ^ 2 := by
      linear_combination (1 - r ^ 2) ^ 2 * hsc_φ
    have hnn : 0 ≤ 4 * ρ ^ 2 * Real.cos s ^ 2 * Real.cos φ ^ 2 := by positivity
    linarith
  have hD0_pos : 0 < D0 := lt_of_lt_of_le hD_pos hD_le_D0
  set A0 := c0 * (1 + ρ ^ 2) + 2 * ρ * c1
  have hA0_eq : A0 = 2 * r * R * (r ^ 2 * (1 - R ^ 2) * Real.cos s * Real.cos φ +
      (1 - r ^ 2) * Real.sin s * Real.sin φ) := by
    dsimp only [A0, c0, c1, ρ]; ring
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith only [hρ0, hρ1]
  set aval := |A0| / (1 - ρ ^ 2)
  have ha_nn : 0 ≤ aval := div_nonneg (abs_nonneg A0) h1ρ.le
  have hmono := D_add_mul_arctan_mono hD_pos hD_le_D0 ha_nn
  have hD0_g : D0 + aval * Real.arctan (aval / D0) =
      D0 * gFn (A0 ^ 2 / ((1 - ρ ^ 2) ^ 2 * D0 ^ 2)) := by
    unfold gFn
    have hsq_eq : Real.sqrt (A0 ^ 2 / ((1 - ρ ^ 2) ^ 2 * D0 ^ 2)) = aval / D0 := by
      have hrew : A0 ^ 2 / ((1 - ρ ^ 2) ^ 2 * D0 ^ 2) = (aval / D0) ^ 2 := by
        dsimp only [aval]; rw [div_pow, div_pow, sq_abs, div_div]
      rw [hrew, Real.sqrt_sq (div_nonneg ha_nn hD0_pos.le)]
    rw [hsq_eq]
    field_simp [hD0_pos.ne']
  have hρ2 : ρ ^ 2 = r ^ 2 * R ^ 2 := by dsimp only [ρ]; ring
  rw [hA0_eq] at hD0_g
  rw [← hρ2]
  have hfac_nn : 0 ≤ 4 / (1 - ρ ^ 2) ^ 2 := by positivity
  calc 4 / (1 - ρ ^ 2) ^ 2 * (D + aval * Real.arctan (aval / D))
      ≤ 4 / (1 - ρ ^ 2) ^ 2 * (D0 + aval * Real.arctan (aval / D0)) :=
        mul_le_mul_of_nonneg_left hmono hfac_nn
    _ = 4 / (1 - ρ ^ 2) ^ 2 * (D0 * gFn ((2 * r * R * (r ^ 2 * (1 - R ^ 2) * Real.cos s * Real.cos φ +
          (1 - r ^ 2) * Real.sin s * Real.sin φ)) ^ 2 / ((1 - ρ ^ 2) ^ 2 * D0 ^ 2))) := by
        rw [hD0_g]

private lemma inner_a_integral_zero {s r φ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hcos : Real.cos φ ≠ 0) :
    ∫ a in (0 : ℝ)..(2 * π), FInt 0 s r a φ = 4 * D1 (Real.cos φ ^ 2) r := by
  set c1 := (1 + r ^ 2) * Real.cos s * Real.cos φ + (1 - r ^ 2) * Real.sin s * Real.sin φ
  set c2 := -(1 + r ^ 2) * Real.sin s * Real.cos φ + (1 - r ^ 2) * Real.cos s * Real.sin φ
  have hF_eq : ∀ a : ℝ, FInt 0 s r a φ =
      |0 + c1 * Real.cos a + c2 * Real.sin a| / (1 + (0 : ℝ) ^ 2 - 2 * 0 * Real.cos a) ^ 2 := by
    intro a; unfold FInt; rw [Real.cos_add, Real.sin_add]; dsimp only [c1, c2]; congr 1
    · congr 1; ring
    · ring
  simp_rw [hF_eq]
  have hsc_s := Real.sin_sq_add_cos_sq s
  have hsc_φ := Real.sin_sq_add_cos_sq φ
  have hD_sq : c1 ^ 2 + c2 ^ 2 = (1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.cos φ ^ 2 := by
    have h1 : c1 ^ 2 + c2 ^ 2 = (1 + r ^ 2) ^ 2 * Real.cos φ ^ 2 + (1 - r ^ 2) ^ 2 * Real.sin φ ^ 2 := by
      dsimp only [c1, c2]
      linear_combination ((1 + r ^ 2) ^ 2 * Real.cos φ ^ 2 + (1 - r ^ 2) ^ 2 * Real.sin φ ^ 2) * hsc_s
    rw [h1]
    linear_combination (1 - r ^ 2) ^ 2 * hsc_φ
  have hgt : (0 : ℝ) ^ 2 < c1 ^ 2 + c2 ^ 2 := by
    rw [hD_sq]
    have h1 := D1_arg_pos (sq_pos_of_ne_zero hcos) hr0 hr1
    linarith
  rw [poisson_mobius_integral (ρ := 0) le_rfl (by norm_num) hgt]
  simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero, one_pow, div_one, zero_mul, mul_zero,
    add_zero, abs_zero, zero_div, Real.arctan_zero]
  unfold D1
  rw [hD_sq]

private lemma four_angle_ineq {R s φ : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) (hφ0 : 0 < φ) (hφ1 : φ < π / 2) :
    IFn R s φ + IFn R s (-φ) + IFn R s (π / 2 - φ) + IFn R s (φ + π / 2) ≤
      IFn 0 s φ + IFn 0 s (-φ) + IFn 0 s (π / 2 - φ) + IFn 0 s (φ + π / 2) := by
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  set q := Real.cos φ ^ 2
  set p := Real.sin s ^ 2
  have hsc_φ := Real.sin_sq_add_cos_sq φ
  have hsc_s := Real.sin_sq_add_cos_sq s
  have hsin_sq : Real.sin φ ^ 2 = 1 - q := by dsimp only [q]; linarith [hsc_φ]
  have hcos_s_sq : Real.cos s ^ 2 = 1 - p := by dsimp only [p]; linarith [hsc_s]
  have hq0 : 0 < q := sq_pos_of_pos hcos_pos
  have hq1 : q < 1 := by
    have : 0 < Real.sin φ ^ 2 := sq_pos_of_pos hsin_pos
    linarith [hsin_sq]
  have hp0 : 0 ≤ p := sq_nonneg _
  have hp1 : p ≤ 1 := by linarith [hsc_s, sq_nonneg (Real.cos s)]
  have hω_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - r ^ 2 * R ^ 2 :=
    fun r hr => one_sub_sq_mul_sq_pos hR0.le hR1 hr.1 hr.2
  -- Evaluate R = 0 side
  have hzero_angle : ∀ ψ : ℝ, Real.cos ψ ≠ 0 → IFn 0 s ψ = 4 * ∫ r in (0 : ℝ)..1, D1 (Real.cos ψ ^ 2) r := by
    intro ψ hψ
    unfold IFn
    have hcongr : Set.EqOn (fun r => ∫ a in (0 : ℝ)..(2 * π), FInt 0 s r a ψ)
        (fun r => 4 * D1 (Real.cos ψ ^ 2) r) (Set.uIcc 0 1) := by
      intro r hr; rw [Set.uIcc_of_le (by norm_num)] at hr
      exact inner_a_integral_zero hr.1 hr.2 hψ
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    ring
  have hRHS_eq : IFn 0 s φ + IFn 0 s (-φ) + IFn 0 s (π / 2 - φ) + IFn 0 s (φ + π / 2) =
      8 * ∫ r in (0 : ℝ)..1, (D1 q r + D2 q r) := by
    have hc1 : Real.cos φ ≠ 0 := hcos_pos.ne'
    have hc2 : Real.cos (-φ) ≠ 0 := by rw [Real.cos_neg]; exact hcos_pos.ne'
    have hc3 : Real.cos (π / 2 - φ) ≠ 0 := by rw [Real.cos_pi_div_two_sub]; exact hsin_pos.ne'
    have hc4 : Real.cos (φ + π / 2) ≠ 0 := by
      rw [show φ + π / 2 = π / 2 + φ by ring, cos_pi_div_two_add']; exact neg_ne_zero.mpr hsin_pos.ne'
    rw [hzero_angle φ hc1, hzero_angle (-φ) hc2, hzero_angle (π / 2 - φ) hc3, hzero_angle (φ + π / 2) hc4]
    have hD_neg : (fun r => D1 (Real.cos (-φ) ^ 2) r) = D1 q := by
      funext r; rw [Real.cos_neg]
    have hD_sub : (fun r => D1 (Real.cos (π / 2 - φ) ^ 2) r) = D2 q := by
      funext r; rw [Real.cos_pi_div_two_sub, hsin_sq]; rfl
    have hD_add : (fun r => D1 (Real.cos (φ + π / 2) ^ 2) r) = D2 q := by
      funext r; rw [show φ + π / 2 = π / 2 + φ by ring, cos_pi_div_two_add', neg_sq, hsin_sq]; rfl
    rw [hD_neg, hD_sub, hD_add]
    have hi1 : IntervalIntegrable (D1 q) volume 0 1 := (D1_continuousOn hq0).intervalIntegrable_of_Icc (by norm_num)
    have hi2 : IntervalIntegrable (D2 q) volume 0 1 := (D2_continuousOn hq1).intervalIntegrable_of_Icc (by norm_num)
    rw [intervalIntegral.integral_add hi1 hi2]
    ring
  -- Bound R side using inner_a_integral_le + concavity of gFn on pairs (φ, -φ) and (π/2 - φ, φ + π/2)
  have hpair_g : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → gFn u + gFn v ≤ 2 * gFn ((u + v) / 2) := by
    intro u v hu hv
    have hm : 0 ≤ (u + v) / 2 := by linarith
    have h1 := gFn_tangent hm hu
    have h2 := gFn_tangent hm hv
    linarith
  have hi_F : ∀ ψ : ℝ, IntervalIntegrable (fun r => ∫ a in (0 : ℝ)..(2 * π), FInt R s r a ψ) volume 0 1 :=
    fun ψ => (inner_a_continuousOn_r (s := s) hR0.le hR1 ψ).intervalIntegrable_of_Icc (by norm_num)
  have hLHS_sum : IFn R s φ + IFn R s (-φ) + IFn R s (π / 2 - φ) + IFn R s (φ + π / 2) =
      (1 - R ^ 2) * ∫ r in (0 : ℝ)..1,
        ((∫ a in (0 : ℝ)..(2 * π), FInt R s r a φ) +
         (∫ a in (0 : ℝ)..(2 * π), FInt R s r a (-φ)) +
         (∫ a in (0 : ℝ)..(2 * π), FInt R s r a (π / 2 - φ)) +
         (∫ a in (0 : ℝ)..(2 * π), FInt R s r a (φ + π / 2))) := by
    unfold IFn
    rw [intervalIntegral.integral_add (((hi_F _).add (hi_F _)).add (hi_F _)) (hi_F _),
        intervalIntegral.integral_add ((hi_F _).add (hi_F _)) (hi_F _),
        intervalIntegral.integral_add (hi_F _) (hi_F _)]
    ring
  have hpt_four : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      (∫ a in (0 : ℝ)..(2 * π), FInt R s r a φ) +
      (∫ a in (0 : ℝ)..(2 * π), FInt R s r a (-φ)) +
      (∫ a in (0 : ℝ)..(2 * π), FInt R s r a (π / 2 - φ)) +
      (∫ a in (0 : ℝ)..(2 * π), FInt R s r a (φ + π / 2)) ≤
      8 * ((D1 q r * gFn ((1 - p) * Y1 R q r + p * Z1 R q r) +
            D2 q r * gFn ((1 - p) * Y2 R q r + p * Z2 R q r)) / (1 - r ^ 2 * R ^ 2) ^ 2) := by
    intro r hr
    have hc1 : Real.cos φ ≠ 0 := hcos_pos.ne'
    have hc2 : Real.cos (-φ) ≠ 0 := by rw [Real.cos_neg]; exact hcos_pos.ne'
    have hc3 : Real.cos (π / 2 - φ) ≠ 0 := by rw [Real.cos_pi_div_two_sub]; exact hsin_pos.ne'
    have hc4 : Real.cos (φ + π / 2) ≠ 0 := by
      rw [show φ + π / 2 = π / 2 + φ by ring, cos_pi_div_two_add']; exact neg_ne_zero.mpr hsin_pos.ne'
    have h1 := inner_a_integral_le (s := s) hR0.le hR1 hr.1 hr.2 hc1
    have h2 := inner_a_integral_le (s := s) hR0.le hR1 hr.1 hr.2 hc2
    have h3 := inner_a_integral_le (s := s) hR0.le hR1 hr.1 hr.2 hc3
    have h4 := inner_a_integral_le (s := s) hR0.le hR1 hr.1 hr.2 hc4
    rw [Real.cos_neg, Real.sin_neg] at h2
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] at h3
    rw [show φ + π / 2 = π / 2 + φ by ring, cos_pi_div_two_add', sin_pi_div_two_add', neg_sq] at h4
    rw [show π / 2 + φ = φ + π / 2 by ring] at h4
    have hD1_eq : D1 (Real.cos φ ^ 2) r = D1 q r := rfl
    rw [hD1_eq] at h1 h2
    have hD2_eq : D1 (Real.sin φ ^ 2) r = D2 q r := by rw [hsin_sq]; rfl
    rw [hD2_eq] at h3 h4
    have hD1_p : 0 < D1 q r := D1_pos hq0 hr.1 hr.2
    have hD2_p : 0 < D2 q r := D2_pos hq1 hr.1 hr.2
    have hω := hω_pos r hr
    set u1 := (2 * r * R * (r ^ 2 * (1 - R ^ 2) * Real.cos s * Real.cos φ +
        (1 - r ^ 2) * Real.sin s * Real.sin φ)) ^ 2 / ((1 - r ^ 2 * R ^ 2) ^ 2 * D1 q r ^ 2)
    set u2 := (2 * r * R * (r ^ 2 * (1 - R ^ 2) * Real.cos s * Real.cos φ +
        (1 - r ^ 2) * Real.sin s * -Real.sin φ)) ^ 2 / ((1 - r ^ 2 * R ^ 2) ^ 2 * D1 q r ^ 2)
    set v1 := (2 * r * R * (r ^ 2 * (1 - R ^ 2) * Real.cos s * Real.sin φ +
        (1 - r ^ 2) * Real.sin s * Real.cos φ)) ^ 2 / ((1 - r ^ 2 * R ^ 2) ^ 2 * D2 q r ^ 2)
    set v2 := (2 * r * R * (r ^ 2 * (1 - R ^ 2) * Real.cos s * -Real.sin φ +
        (1 - r ^ 2) * Real.sin s * Real.cos φ)) ^ 2 / ((1 - r ^ 2 * R ^ 2) ^ 2 * D2 q r ^ 2)
    have havg1 : (u1 + u2) / 2 = (1 - p) * Y1 R q r + p * Z1 R q r := by
      dsimp only [u1, u2]; unfold Y1 Z1
      set ω := 1 - r ^ 2 * R ^ 2
      have hω_ne : ω ≠ 0 := hω.ne'
      field_simp [hω_ne, hD1_p.ne']
      rw [← hcos_s_sq, ← hsin_sq]; dsimp only [p, q]; ring
    have havg2 : (v1 + v2) / 2 = (1 - p) * Y2 R q r + p * Z2 R q r := by
      dsimp only [v1, v2]; unfold Y2 Z2
      set ω := 1 - r ^ 2 * R ^ 2
      have hω_ne : ω ≠ 0 := hω.ne'
      field_simp [hω_ne, hD2_p.ne']
      rw [← hcos_s_sq, ← hsin_sq]; dsimp only [p, q]; ring
    have hp1_g := hpair_g u1 u2 (by dsimp only [u1]; positivity) (by dsimp only [u2]; positivity)
    have hp2_g := hpair_g v1 v2 (by dsimp only [v1]; positivity) (by dsimp only [v2]; positivity)
    rw [havg1] at hp1_g
    rw [havg2] at hp2_g
    have hfac_nn : 0 ≤ 4 / (1 - r ^ 2 * R ^ 2) ^ 2 := by positivity
    have hsum12 : (4 / (1 - r ^ 2 * R ^ 2) ^ 2) * (D1 q r * gFn u1) +
        (4 / (1 - r ^ 2 * R ^ 2) ^ 2) * (D1 q r * gFn u2) ≤
        8 * (D1 q r * gFn ((1 - p) * Y1 R q r + p * Z1 R q r) / (1 - r ^ 2 * R ^ 2) ^ 2) := by
      have hlhs : (4 / (1 - r ^ 2 * R ^ 2) ^ 2) * (D1 q r * gFn u1) +
          (4 / (1 - r ^ 2 * R ^ 2) ^ 2) * (D1 q r * gFn u2) =
          (4 / (1 - r ^ 2 * R ^ 2) ^ 2) * D1 q r * (gFn u1 + gFn u2) := by ring
      have hrhs : (4 / (1 - r ^ 2 * R ^ 2) ^ 2) * D1 q r * (2 * gFn ((1 - p) * Y1 R q r + p * Z1 R q r)) =
          8 * (D1 q r * gFn ((1 - p) * Y1 R q r + p * Z1 R q r) / (1 - r ^ 2 * R ^ 2) ^ 2) := by ring
      rw [hlhs, ← hrhs]
      exact mul_le_mul_of_nonneg_left hp1_g (mul_nonneg hfac_nn hD1_p.le)
    have hsum34 : (4 / (1 - r ^ 2 * R ^ 2) ^ 2) * (D2 q r * gFn v1) +
        (4 / (1 - r ^ 2 * R ^ 2) ^ 2) * (D2 q r * gFn v2) ≤
        8 * (D2 q r * gFn ((1 - p) * Y2 R q r + p * Z2 R q r) / (1 - r ^ 2 * R ^ 2) ^ 2) := by
      have hlhs : (4 / (1 - r ^ 2 * R ^ 2) ^ 2) * (D2 q r * gFn v1) +
          (4 / (1 - r ^ 2 * R ^ 2) ^ 2) * (D2 q r * gFn v2) =
          (4 / (1 - r ^ 2 * R ^ 2) ^ 2) * D2 q r * (gFn v1 + gFn v2) := by ring
      have hrhs : (4 / (1 - r ^ 2 * R ^ 2) ^ 2) * D2 q r * (2 * gFn ((1 - p) * Y2 R q r + p * Z2 R q r)) =
          8 * (D2 q r * gFn ((1 - p) * Y2 R q r + p * Z2 R q r) / (1 - r ^ 2 * R ^ 2) ^ 2) := by ring
      rw [hlhs, ← hrhs]
      exact mul_le_mul_of_nonneg_left hp2_g (mul_nonneg hfac_nn hD2_p.le)
    have hadd_all : 8 * (D1 q r * gFn ((1 - p) * Y1 R q r + p * Z1 R q r) / (1 - r ^ 2 * R ^ 2) ^ 2) +
        8 * (D2 q r * gFn ((1 - p) * Y2 R q r + p * Z2 R q r) / (1 - r ^ 2 * R ^ 2) ^ 2) =
        8 * ((D1 q r * gFn ((1 - p) * Y1 R q r + p * Z1 R q r) +
              D2 q r * gFn ((1 - p) * Y2 R q r + p * Z2 R q r)) / (1 - r ^ 2 * R ^ 2) ^ 2) := by ring
    linarith [h1, h2, h3, h4, hsum12, hsum34, hadd_all]
  have hi_U : IntervalIntegrable
      (fun r => (D1 q r * gFn ((1 - p) * Y1 R q r + p * Z1 R q r) +
        D2 q r * gFn ((1 - p) * Y2 R q r + p * Z2 R q r)) / (1 - r ^ 2 * R ^ 2) ^ 2) volume 0 1 := by
    have hY1_cont : ContinuousOn (Y1 R q) (Set.Icc 0 1) := Y1_continuousOn hR0.le hR1 hq0
    have hY2_cont : ContinuousOn (Y2 R q) (Set.Icc 0 1) := Y2_continuousOn hR0.le hR1 hq1
    have hg1 := gFn_continuousOn.comp ((continuousOn_const.mul hY1_cont).add
      (continuousOn_const.mul (Z1_continuousOn hR0.le hR1 hq0)))
      (fun r _ => add_nonneg (mul_nonneg (sub_nonneg.mpr hp1) (Y1_nonneg hq0.le)) (mul_nonneg hp0 (Z1_nonneg hq1.le)))
    have hg2 := gFn_continuousOn.comp ((continuousOn_const.mul hY2_cont).add
      (continuousOn_const.mul (Z2_continuousOn hR0.le hR1 hq1)))
      (fun r _ => add_nonneg (mul_nonneg (sub_nonneg.mpr hp1) (Y2_nonneg hq1.le)) (mul_nonneg hp0 (Z2_nonneg hq0.le)))
    have hc : ContinuousOn
        (fun r => (D1 q r * gFn ((1 - p) * Y1 R q r + p * Z1 R q r) +
          D2 q r * gFn ((1 - p) * Y2 R q r + p * Z2 R q r)) / (1 - r ^ 2 * R ^ 2) ^ 2) (Set.Icc 0 1) := by
      apply ContinuousOn.div
      · exact ((D1_continuousOn hq0).mul hg1).add ((D2_continuousOn hq1).mul hg2)
      · exact (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).pow 2
      · intro r hr; exact (sq_pos_of_pos (hω_pos r hr)).ne'
    exact hc.intervalIntegrable_of_Icc (by norm_num)
  have h1R2 : 0 ≤ 1 - R ^ 2 := by nlinarith only [hR0, hR1]
  have hint_mono : ∫ r in (0 : ℝ)..1,
        ((∫ a in (0 : ℝ)..(2 * π), FInt R s r a φ) +
         (∫ a in (0 : ℝ)..(2 * π), FInt R s r a (-φ)) +
         (∫ a in (0 : ℝ)..(2 * π), FInt R s r a (π / 2 - φ)) +
         (∫ a in (0 : ℝ)..(2 * π), FInt R s r a (φ + π / 2))) ≤
      8 * ∫ r in (0 : ℝ)..1,
        (D1 q r * gFn ((1 - p) * Y1 R q r + p * Z1 R q r) +
         D2 q r * gFn ((1 - p) * Y2 R q r + p * Z2 R q r)) / (1 - r ^ 2 * R ^ 2) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by norm_num)
      ((((hi_F _).add (hi_F _)).add (hi_F _)).add (hi_F _)) (hi_U.const_mul 8) hpt_four
  have hrad := canonical_radial_ineq_symm hR0 hR1 hp0 hp1 hq0 hq1
  rw [hLHS_sum, hRHS_eq]
  have hmul := mul_le_mul_of_nonneg_left hint_mono h1R2
  linarith [hmul, hrad]

private lemma main_proof (R s : ℝ) (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    OMA.S_mo_365805.G R s ≤ OMA.S_mo_365805.G 0 s := by
  by_cases hR_eq0 : R = 0
  · subst hR_eq0; exact le_rfl
  by_cases hR_eq1 : R = 1
  · subst hR_eq1
    unfold OMA.S_mo_365805.G
    have hzero : (1 - (1 : ℝ) ^ 2) * ∫ r in (0 : ℝ)..1, ∫ a in (0 : ℝ)..(2 * π),
        OMA.S_mo_365805.A 1 s r a = 0 := by ring
    rw [hzero]
    have hA_nn : ∀ r a : ℝ, 0 ≤ OMA.S_mo_365805.A 0 s r a := by
      intro r a; unfold OMA.S_mo_365805.A; positivity
    have hinner_nn : ∀ r : ℝ, 0 ≤ ∫ a in (0 : ℝ)..(2 * π), OMA.S_mo_365805.A 0 s r a := fun r =>
      intervalIntegral.integral_nonneg (by positivity) (fun a _ => hA_nn r a)
    have houter_nn : 0 ≤ ∫ r in (0 : ℝ)..1, ∫ a in (0 : ℝ)..(2 * π), OMA.S_mo_365805.A 0 s r a :=
      intervalIntegral.integral_nonneg (by norm_num) (fun r _ => hinner_nn r)
    simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero, one_mul]
    exact houter_nn
  have hR_pos : 0 < R := lt_of_le_of_ne hR0 (Ne.symm hR_eq0)
  have hR_lt1 : R < 1 := lt_of_le_of_ne hR1 hR_eq1
  rw [G_eq_quarter_integral_IFn hR0 hR_lt1, G_eq_quarter_integral_IFn le_rfl (by norm_num),
      integral_IFn_fold hR0 hR_lt1, integral_IFn_fold le_rfl (by norm_num)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hpi2 : (0 : ℝ) ≤ π / 2 := by positivity
  rw [intervalIntegral.integral_of_le hpi2, intervalIntegral.integral_of_le hpi2]
  have hcontR : Continuous (fun φ => IFn R s φ + IFn R s (-φ) + IFn R s (π / 2 - φ) + IFn R s (φ + π / 2)) := by
    have hc := IFn_continuous (s := s) hR0 hR_lt1
    exact ((hc.add (hc.comp continuous_neg)).add (hc.comp (continuous_const.sub continuous_id))).add
      (hc.comp (continuous_id.add continuous_const))
  have hcont0 : Continuous (fun φ => IFn 0 s φ + IFn 0 s (-φ) + IFn 0 s (π / 2 - φ) + IFn 0 s (φ + π / 2)) := by
    have hc := IFn_continuous (s := s) le_rfl (by norm_num)
    exact ((hc.add (hc.comp continuous_neg)).add (hc.comp (continuous_const.sub continuous_id))).add
      (hc.comp (continuous_id.add continuous_const))
  apply MeasureTheory.integral_mono_ae
    (hcontR.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (hcont0.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hne_end : ∀ᵐ φ ∂volume.restrict (Set.Ioc (0 : ℝ) (π / 2)), φ ≠ π / 2 :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_end] with φ hφ hne
  exact four_angle_ineq hR_pos hR_lt1 hφ.1 (lt_of_le_of_ne hφ.2 hne)

end OMA_mo_365805_Proof

theorem OMA.solution : type_of% @OMA.S_mo_365805.main :=
  OMA_mo_365805_Proof.main_proof
