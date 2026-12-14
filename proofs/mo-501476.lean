import OMAStatements.S_mo_501476

-- Crux: For every real p, q, b with 1 ≤ q, q ≤ p + 1, and 0 ≤ b,
-- writing a = (p + 1) / q, the integral of t ^ p * (1 - t ^ q) ^ b
-- from 0 to 1 equals Gamma a * Gamma (b + 1) / (Gamma (a + b + 1) * q).

open MeasureTheory Set
open scoped Pointwise
open OMA.S_mo_501476

private theorem realBeta (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ x : ℝ in 0..1, x ^ (a - 1) * (1 - x) ^ (b - 1)) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  calc
    _ = Complex.betaIntegral (a : ℂ) (b : ℂ) := by
      unfold Complex.betaIntegral
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      push_cast
      simp only [Complex.ofReal_cpow hx.1, Complex.ofReal_cpow (sub_nonneg.mpr hx.2),
        Complex.ofReal_sub, Complex.ofReal_one]
    _ = _ := by
      rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa) (by simpa)]
      push_cast [Complex.Gamma_ofReal]
      rw [← Complex.ofReal_add, Complex.Gamma_ofReal]

private theorem sliceIntegral (p q b : ℝ) (hq : 1 ≤ q) (hp : q ≤ p + 1)
    (hb : 0 ≤ b) :
    (∫ t : ℝ in 0..1, t ^ p * (1 - t ^ q) ^ b) =
      Real.Gamma ((p + 1) / q) * Real.Gamma (b + 1) /
        (Real.Gamma ((p + 1) / q + b + 1) * q) := by
  let a : ℝ := (p + 1) / q
  have hq0 : 0 < q := by linarith
  have ha : 1 ≤ a := (le_div_iff₀ hq0).2 (by simpa)
  let g : ℝ → ℝ := fun x ↦ x ^ (a - 1) * (1 - x) ^ b
  have hgc : Continuous g := (Real.continuous_rpow_const (by linarith)).mul
    ((Real.continuous_rpow_const hb).comp (continuous_const.sub continuous_id))
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := (1 : ℝ)) (g := g)
    (fun x _ ↦ Real.hasDerivAt_rpow_const (Or.inr hq) :
      ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ q) (q * x ^ (q - 1)) x)
    ((continuous_const.mul (Real.continuous_rpow_const (by linarith))).continuousOn) hgc
  rw [Real.zero_rpow hq0.ne', Real.one_rpow] at hsub
  have hbeta : (∫ x : ℝ in 0..1, g x) =
      Real.Gamma a * Real.Gamma (b + 1) / Real.Gamma (a + b + 1) := by
    simpa only [g, add_sub_cancel_right, ← add_assoc] using
      realBeta a (b + 1) (by linarith) (by linarith)
  have hintegrand : (∫ t : ℝ in 0..1, (g ∘ fun t : ℝ ↦ t ^ q) t * (q * t ^ (q - 1))) =
      ∫ t : ℝ in 0..1, q * (t ^ p * (1 - t ^ q) ^ b) := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    change ((t ^ q) ^ (a - 1) * (1 - t ^ q) ^ b) * (q * t ^ (q - 1)) = _
    rw [← Real.rpow_mul ht.1.le]
    calc
      _ = q * ((t ^ (q * (a - 1)) * t ^ (q - 1)) * (1 - t ^ q) ^ b) := by ring
      _ = _ := by
        rw [← Real.rpow_add ht.1]
        congr 3
        dsimp [a]
        field_simp
        ring
  rw [hintegrand, intervalIntegral.integral_const_mul, hbeta] at hsub
  change _ = Real.Gamma a * Real.Gamma (b + 1) / (Real.Gamma (a + b + 1) * q)
  rw [← div_div]
  exact (eq_div_iff hq0.ne').2 (by simpa [mul_comm] using hsub)

private def region (n : ℕ) (c : ℝ) : Set (Space n) :=
  {x | radialPower n x < x.1 * c}

private theorem radial_nonneg (n : ℕ) (x : Space n) : 0 ≤ radialPower n x :=
  Real.rpow_nonneg (by positivity) _

private theorem radial_pos (n : ℕ) (x : Space n) (hx : 0 < x.1) :
    0 < radialPower n x :=
  Real.rpow_pos_of_pos (by nlinarith [sq_nonneg ‖x.2‖, sq_pos_of_pos hx]) _

private theorem radial_cont (n : ℕ) : Continuous (radialPower n) := by
  unfold radialPower
  exact (Real.continuous_rpow_const (by positivity)).comp
    ((continuous_fst.pow 2).add (continuous_snd.norm.pow 2))

private theorem region_measurable (n : ℕ) (c : ℝ) : MeasurableSet (region n c) :=
  measurableSet_lt (radial_cont n).measurable (continuous_fst.mul continuous_const).measurable

private theorem region_fst_pos {n : ℕ} {c : ℝ} (hc : 0 < c) {x : Space n}
    (hx : x ∈ region n c) : 0 < x.1 := by
  have hx' : 0 < x.1 * c := (radial_nonneg n x).trans_lt hx
  exact pos_of_mul_pos_left hx' hc.le

private theorem region_fst_power_lt {n : ℕ} {c : ℝ} (hc : 0 < c) {x : Space n}
    (hx : x ∈ region n c) : x.1 ^ ((n : ℝ) - 1) < c := by
  have ht := region_fst_pos hc hx
  have hle : (x.1 ^ 2) ^ ((n : ℝ) / 2) ≤ radialPower n x :=
    Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le] at hle
  norm_num only [Nat.cast_ofNat] at hle
  rw [show (2 : ℝ) * ((n : ℝ) / 2) = n by ring] at hle
  have hh : x.1 ^ (n : ℝ) < x.1 * c := hle.trans_lt hx
  rw [Real.rpow_sub_one ht.ne', div_lt_iff₀ ht, mul_comm c]
  exact hh

private theorem unit_slice_inside {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Prod.mk t ⁻¹' region n 1 =
      Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1)))
        (Real.sqrt (t ^ (2 / (n : ℝ)) - t ^ 2)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) / 2 := by linarith
  have hpow : (t ^ (2 / (n : ℝ))) ^ ((n : ℝ) / 2) = t := by
    rw [← Real.rpow_mul ht.1.le, show 2 / (n : ℝ) * (n / 2) = 1 by field_simp,
      Real.rpow_one]
  ext y
  change ((t ^ 2 + ‖y‖ ^ 2) ^ ((n : ℝ) / 2) < t * 1) ↔ _
  have he := Real.rpow_lt_rpow_iff (add_nonneg (sq_nonneg t) (sq_nonneg ‖y‖))
    (Real.rpow_nonneg ht.1.le (2 / (n : ℝ))) hd
  rw [hpow] at he
  rw [mul_one, he]
  rw [Metric.mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg y)]
  rw [lt_sub_iff_add_lt, add_comm]

private theorem unit_slice_outside {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) :
    Prod.mk t ⁻¹' region n 1 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < t := region_fst_pos zero_lt_one hy
  have hlt : t ^ ((n : ℝ) - 1) < 1 := region_fst_power_lt zero_lt_one hy
  have he := Real.rpow_lt_rpow_iff hpos.le (y := 1) zero_le_one
    (show 0 < (n : ℝ) - 1 by linarith)
  rw [Real.one_rpow] at he
  exact ht ⟨hpos, he.mp hlt⟩

-- The fibers of the unit region are Euclidean balls. Their volumes give the beta integral.
private theorem volume_region_one (n : ℕ) (hn : 2 ≤ n) :
    volume (region n 1) = ENNReal.ofReal (normalization n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) := by linarith
  have hs : (↑(n - 1) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  let _ : Nonempty (Fin (n - 1)) := Fin.pos_iff_nonempty.mp (by omega)
  let radius : ℝ → ℝ := fun t ↦ Real.sqrt (t ^ (2 / (n : ℝ)) - t ^ 2)
  let C : ℝ := Real.sqrt Real.pi ^ (n - 1) / Real.Gamma ((n - 1 : ℕ) / (2 : ℝ) + 1)
  let density : ℝ → ℝ := fun t ↦ C * radius t ^ (n - 1)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact div_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le
  have hcont : Continuous density := continuous_const.mul
    ((Real.continuous_sqrt.comp
      ((Real.continuous_rpow_const (by positivity)).sub (continuous_id.pow 2))).pow _)
  have hnn : ∀ t, 0 ≤ density t := fun t ↦ mul_nonneg hC (pow_nonneg (Real.sqrt_nonneg _) _)
  rw [Measure.volume_eq_prod, Measure.prod_apply (region_measurable n 1)]
  calc
    _ = ∫⁻ t : ℝ, (Ioo (0 : ℝ) 1).indicator (fun t ↦ ENNReal.ofReal (density t)) t := by
      apply lintegral_congr
      intro t
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem ht, unit_slice_inside hn ht, EuclideanSpace.volume_ball,
          Fintype.card_fin]
        change ENNReal.ofReal (radius t) ^ (n - 1) * ENNReal.ofReal C = _
        rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), mul_comm,
          ← ENNReal.ofReal_mul hC]
      · rw [indicator_of_notMem ht, unit_slice_outside hn ht, measure_empty]
    _ = ENNReal.ofReal (∫ t : ℝ in 0..1, density t) := by
      rw [lintegral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]
      exact (ofReal_integral_eq_lintegral_ofReal
        ((hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self) (Filter.Eventually.of_forall hnn)).symm
    _ = _ := by
      congr 1
      let p : ℝ := ((n : ℝ) - 1) / n
      let q : ℝ := 2 * ((n : ℝ) - 1) / n
      let b : ℝ := ((n : ℝ) - 1) / 2
      have hq : 1 ≤ q := (le_div_iff₀ hd).2 (by linarith)
      have hp : q ≤ p + 1 := by
        calc
          q ≤ ((n : ℝ) - 1 + n) / n :=
            div_le_div_of_nonneg_right (by linarith) hd.le
          _ = p + 1 := by dsimp [p]; rw [add_div, div_self hd.ne']
      have hb : 0 ≤ b := by dsimp [b]; linarith
      have heq : (∫ t : ℝ in 0..1, density t) =
          ∫ t : ℝ in 0..1, C * (t ^ p * (1 - t ^ q) ^ b) := by
        apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
        intro t ht
        have hr : t ^ (2 / (n : ℝ)) - t ^ 2 = t ^ (2 / (n : ℝ)) * (1 - t ^ q) := by
          rw [mul_sub, mul_one, ← Real.rpow_add ht.1, ← Real.rpow_natCast]
          congr 2
          dsimp [q]
          field_simp
          ring
        have hq' : 0 ≤ 1 - t ^ q := by
          have hle : t ^ q ≤ (1 : ℝ) ^ q :=
            Real.rpow_le_rpow ht.1.le ht.2.le (by linarith)
          rw [Real.one_rpow] at hle
          exact sub_nonneg.mpr hle
        have ht' : 0 ≤ t ^ (2 / (n : ℝ)) := Real.rpow_nonneg ht.1.le _
        dsimp only [density, radius]
        rw [hr, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg ht' hq'),
          show (1 / 2 : ℝ) * ↑(n - 1) = b by rw [hs]; dsimp [b]; ring,
          Real.mul_rpow ht' hq', ← Real.rpow_mul ht.1.le,
          show 2 / (n : ℝ) * b = p by dsimp [p, b]; ring]
      have ha : (p + 1) / q = (2 * (n : ℝ) - 1) / (2 * n - 2) := by
        dsimp [p, q]
        field_simp
        ring
      let v : ℝ := (n : ℝ) ^ 2 / (2 * n - 2)
      have hv : 0 < v := div_pos (by positivity) (by linarith)
      have hab : (p + 1) / q + b + 1 = v + 1 := by
        rw [ha]
        dsimp [b, v]
        field_simp
        ring
      have hC' : C = Real.pi ^ b / Real.Gamma (b + 1) := by
        have hpi : Real.sqrt Real.pi ^ (n - 1) = Real.pi ^ b := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg, hs]
          congr 1
          dsimp [b]
          ring
        dsimp [C]
        rw [hpi, hs]
      rw [heq, intervalIntegral.integral_const_mul, sliceIntegral p q b hq hp hb,
        hab, ha, hC', Real.Gamma_add_one hv.ne']
      unfold normalization gammaRatio
      change _ = Real.pi ^ b * (_ / Real.Gamma v) / _
      have hgamma := (Real.Gamma_pos_of_pos (show 0 < b + 1 by linarith)).ne'
      have hden := (Real.Gamma_pos_of_pos hv).ne'
      have hscale : v * q = (n : ℝ) := by
        let D : ℝ := 2 * (n : ℝ) - 2
        have hD : D ≠ 0 := by dsimp [D]; linarith
        change (n : ℝ) ^ 2 / D * (2 * ((n : ℝ) - 1) / n) = n
        rw [show 2 * ((n : ℝ) - 1) = D by dsimp [D]; ring, div_mul_div_comm]
        calc
          _ = (n : ℝ) * (D * n) / (D * n) := by congr 1; ring
          _ = _ := mul_div_cancel_right₀ _ (mul_ne_zero hD hd.ne')
      rw [show v * Real.Gamma v * q = Real.Gamma v * (n : ℝ) by
        rw [mul_comm v, mul_assoc, hscale]]
      field_simp [hgamma, hden, hd.ne']

private theorem radial_smul (n : ℕ) {r : ℝ} (hr : 0 < r) (x : Space n) :
    radialPower n (r • x) = r ^ (n : ℝ) * radialPower n x := by
  change ((r * x.1) ^ 2 + ‖r • x.2‖ ^ 2) ^ ((n : ℝ) / 2) = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    show (r * x.1) ^ 2 + (r * ‖x.2‖) ^ 2 = r ^ 2 * (x.1 ^ 2 + ‖x.2‖ ^ 2) by ring,
    Real.mul_rpow (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  norm_num only [Nat.cast_ofNat]
  rw [show (2 : ℝ) * ((n : ℝ) / 2) = n by ring]
  rfl

private theorem smul_region_one (n : ℕ) {r : ℝ} (hr : 0 < r) :
    r • region n 1 = region n (r ^ ((n : ℝ) - 1)) := by
  have hmem (x : Space n) :
      r • x ∈ region n (r ^ ((n : ℝ) - 1)) ↔ x ∈ region n 1 := by
    change radialPower n (r • x) < (r * x.1) * r ^ ((n : ℝ) - 1) ↔
      radialPower n x < x.1 * 1
    rw [radial_smul n hr, Real.rpow_sub_one hr.ne', mul_one,
      show r * x.1 * (r ^ (n : ℝ) / r) = r ^ (n : ℝ) * x.1 by
        field_simp]
    exact mul_lt_mul_iff_right₀ (Real.rpow_pos_of_pos hr _)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hmem x).mpr hx
  · intro hy
    have he : r • (r⁻¹ • y) = y := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    exact ⟨r⁻¹ • y, (hmem _).mp (by rw [he]; exact hy), he⟩

private theorem gammaRatio_pos {d : ℝ} (hd : 2 ≤ d) : 0 < gammaRatio d := by
  unfold gammaRatio
  exact div_pos
    (Real.Gamma_pos_of_pos (div_pos (by linarith) (by linarith)))
    (Real.Gamma_pos_of_pos (div_pos (by positivity) (by linarith)))

private theorem normalization_pos {d : ℝ} (hd : 2 ≤ d) : 0 < normalization d := by
  unfold normalization
  exact div_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (gammaRatio_pos hd)) (by linarith)

private theorem volume_region (n : ℕ) (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) :
    volume (region n c) =
      ENNReal.ofReal (normalization n * c ^ ((n : ℝ) / ((n : ℝ) - 1))) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have he : 0 < (n : ℝ) - 1 := by linarith
  let r : ℝ := c ^ (1 / ((n : ℝ) - 1))
  have hr : 0 < r := Real.rpow_pos_of_pos hc _
  have hrpow : r ^ ((n : ℝ) - 1) = c := by
    dsimp [r]
    rw [← Real.rpow_mul hc.le, div_mul_cancel₀ _ he.ne', Real.rpow_one]
  have hs := smul_region_one n hr
  rw [hrpow] at hs
  have hdim : Module.finrank ℝ (Space n) = n := by
    change Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin (n - 1))) = n
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    omega
  let _ : (volume : Measure (Space n)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  rw [← hs, Measure.addHaar_smul_of_nonneg volume hr.le, hdim, volume_region_one n hn,
    ← ENNReal.ofReal_mul (pow_nonneg hr.le _), mul_comm]
  congr 2
  dsimp [r]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
  congr 1
  ring

private theorem region_eq_superlevel (n : ℕ) {t : ℝ} (ht : 0 < t) :
    region n t⁻¹ = {x | t < kernel n x} := by
  ext x
  change radialPower n x < x.1 * t⁻¹ ↔ t < x.1 / radialPower n x
  constructor
  · intro hx
    have hx' : x ∈ region n t⁻¹ := hx
    have hpos := region_fst_pos (inv_pos.mpr ht) hx'
    rw [lt_div_iff₀ (radial_pos n x hpos), mul_comm]
    exact (lt_div_iff₀ ht).mp (by simpa only [div_eq_mul_inv] using hx)
  · intro hx
    have hpos : 0 < x.1 := by
      by_contra! h
      exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg h (radial_nonneg n x)))
        (ht.trans hx)
    rw [lt_div_iff₀ (radial_pos n x hpos), mul_comm] at hx
    simpa only [div_eq_mul_inv] using (lt_div_iff₀ ht).mpr hx

private theorem region_mono {n : ℕ} {c c' : ℝ} (hc : 0 < c) (hle : c ≤ c') :
    region n c ⊆ region n c' := by
  intro x hx
  exact (show radialPower n x < x.1 * c from hx).trans_le
    (mul_le_mul_of_nonneg_left hle (region_fst_pos hc hx).le)

-- The layer-cake integral has constant superlevel volume up to u and a power-law tail.
private theorem kernel_region_integral (n : ℕ) (hn : 2 ≤ n) {u : ℝ} (hu : 0 < u) :
    (∫ x in region n u⁻¹, kernel n x) =
      (n : ℝ) * normalization n * u ^ (1 - (n : ℝ) / ((n : ℝ) - 1)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have he : 0 < (n : ℝ) - 1 := by linarith
  let A : ℝ := normalization n
  let s : ℝ := -((n : ℝ) / ((n : ℝ) - 1))
  have hA : 0 < A := normalization_pos hn'
  have hs : s < -1 := by
    have hh : 1 < (n : ℝ) / ((n : ℝ) - 1) :=
      (lt_div_iff₀ he).2 (by linarith)
    exact neg_lt_neg hh
  let μ : Measure (Space n) := volume.restrict (region n u⁻¹)
  have hmeas : Measurable (kernel n) :=
    measurable_fst.div (radial_cont n).measurable
  have hnon : 0 ≤ᵐ[μ] kernel n := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Space n)))
      (region_measurable n u⁻¹)] with x hx
    exact div_nonneg (region_fst_pos (inv_pos.mpr hu) hx).le (radial_nonneg n x)
  have htail (t : ℝ) (ht : 0 < t) :
      μ {x | t < kernel n x} = volume (region n t⁻¹ ∩ region n u⁻¹) := by
    rw [← region_eq_superlevel n ht]
    exact Measure.restrict_apply (region_measurable n t⁻¹)
  have hv (t : ℝ) (ht : 0 < t) : volume (region n t⁻¹) = ENNReal.ofReal (A * t ^ s) := by
    rw [volume_region n hn (inv_pos.mpr ht), Real.inv_rpow ht.le]
    dsimp [A, s]
    rw [Real.rpow_neg ht.le]
  have hlo : (∫⁻ t in Ioc (0 : ℝ) u, μ {x | t < kernel n x}) =
      ENNReal.ofReal (A * u ^ s * u) := by
    calc
      _ = ∫⁻ _ in Ioc (0 : ℝ) u, ENNReal.ofReal (A * u ^ s) := by
        apply setLIntegral_congr_fun measurableSet_Ioc
        intro t ht
        change μ {x | t < kernel n x} = ENNReal.ofReal (A * u ^ s)
        have hin := region_mono (n := n) (inv_pos.mpr hu) ((inv_le_inv₀ hu ht.1).mpr ht.2)
        rw [htail t ht.1, inter_eq_right.mpr hin, hv u hu]
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
          ← ENNReal.ofReal_mul (mul_nonneg hA.le (Real.rpow_nonneg hu.le _))]
  have hhi : (∫⁻ t in Ioi u, μ {x | t < kernel n x}) =
      ENNReal.ofReal (A * (-u ^ (s + 1) / (s + 1))) := by
    calc
      _ = ∫⁻ t in Ioi u, ENNReal.ofReal (A * t ^ s) := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro t ht
        have ht0 : 0 < t := hu.trans ht
        change μ {x | t < kernel n x} = ENNReal.ofReal (A * t ^ s)
        have hin := region_mono (n := n) (inv_pos.mpr ht0) ((inv_le_inv₀ ht0 hu).mpr ht.le)
        rw [htail t ht0, inter_eq_left.mpr hin, hv t ht0]
      _ = _ := by
        have hi : IntegrableOn (fun t : ℝ ↦ A * t ^ s) (Ioi u) :=
          (integrableOn_Ioi_rpow_of_lt hs hu).const_mul A
        have hp : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi u)] (fun t : ℝ ↦ A * t ^ s) := by
          filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
          exact mul_nonneg hA.le (Real.rpow_nonneg (hu.trans ht).le _)
        rw [← ofReal_integral_eq_lintegral_ofReal hi hp, integral_const_mul,
          integral_Ioi_rpow_of_lt hs hu]
  have hlo_nn : 0 ≤ A * u ^ s * u := mul_nonneg
    (mul_nonneg hA.le (Real.rpow_nonneg hu.le _)) hu.le
  have hhi_nn : 0 ≤ A * (-u ^ (s + 1) / (s + 1)) := mul_nonneg hA.le
    (div_nonneg_of_nonpos (neg_nonpos.mpr (Real.rpow_nonneg hu.le _)) (by linarith))
  have hdis : Disjoint (Ioc (0 : ℝ) u) (Ioi u) := Ioc_disjoint_Ioi le_rfl
  change (∫ x, kernel n x ∂μ) = _
  rw [integral_eq_lintegral_of_nonneg_ae hnon hmeas.aestronglyMeasurable,
    lintegral_eq_lintegral_meas_lt μ hnon hmeas.aemeasurable,
    ← Ioc_union_Ioi_eq_Ioi hu.le, lintegral_union measurableSet_Ioi hdis, hlo, hhi,
    ← ENNReal.ofReal_add hlo_nn hhi_nn, ENNReal.toReal_ofReal (add_nonneg hlo_nn hhi_nn)]
  have hsone : s + 1 = -1 / ((n : ℝ) - 1) := by
    dsimp [s]
    field_simp
    ring
  have hcoef : 1 - 1 / (s + 1) = (n : ℝ) := by
    rw [hsone]
    field_simp
    ring
  have hexp : s + 1 = 1 - (n : ℝ) / ((n : ℝ) - 1) := by dsimp [s]; ring
  calc
    _ = A * u ^ (s + 1) * (1 - 1 / (s + 1)) := by
      rw [Real.rpow_add hu, Real.rpow_one]
      ring
    _ = _ := by rw [hcoef, hexp]; ring

private theorem normalization_mul_cutoff {d : ℝ} (hd : 2 ≤ d) (m : ℝ) :
    normalization d * cutoff d m =
      normalization d ^ (1 - 1 / d) * m ^ (1 / d) := by
  let A : ℝ := normalization d
  have hA : 0 < A := normalization_pos hd
  change A * (A ^ (-(1 / d)) * m ^ (1 / d)) = _
  rw [← mul_assoc]
  congr 1
  calc
    A * A ^ (-(1 / d)) = A ^ (1 : ℝ) * A ^ (-(1 / d)) := by rw [Real.rpow_one]
    _ = A ^ (1 - 1 / d) := by rw [← Real.rpow_add hA, ← sub_eq_add_neg]

private theorem value_eq_cutoff {d : ℝ} (hd : 2 ≤ d) (m : ℝ) :
    normalization d * cutoff d m / ballVolume d = value d m := by
  have hd0 : 0 < d := by linarith
  have hhalf : 0 < d / 2 := by linarith
  let p : ℝ := 1 - 1 / d
  let z : ℝ := ((d - 1) / 2) * p
  let w : ℝ := 1 - 1 / (2 * d)
  have hexpand : normalization d ^ p =
      Real.pi ^ z * gammaRatio d ^ p / d ^ p := by
    unfold normalization
    rw [Real.div_rpow (mul_nonneg (Real.rpow_nonneg Real.pi_nonneg _) (gammaRatio_pos hd).le) hd0.le,
      Real.mul_rpow (Real.rpow_nonneg Real.pi_nonneg _) (gammaRatio_pos hd).le,
      ← Real.rpow_mul Real.pi_nonneg]
  have hnexp : d ^ p = d / d ^ (1 / d) := by
    dsimp [p]
    rw [Real.rpow_sub hd0, Real.rpow_one]
  have hpi : Real.pi ^ (d / 2) = Real.pi ^ z * Real.pi ^ w := by
    rw [← Real.rpow_add Real.pi_pos]
    congr 1
    dsimp [z, p, w]
    field_simp
    ring
  rw [normalization_mul_cutoff hd, hexpand, hnexp, ballVolume,
    Real.Gamma_add_one hhalf.ne', hpi]
  unfold value
  change _ = Real.Gamma (d / 2) * d ^ (1 / d) / (2 * Real.pi ^ w) *
    gammaRatio d ^ p * m ^ (1 / d)
  field_simp [(Real.Gamma_pos_of_pos hhalf).ne',
    (Real.rpow_pos_of_pos hd0 (1 / d)).ne',
    (Real.rpow_pos_of_pos Real.pi_pos z).ne',
    (Real.rpow_pos_of_pos Real.pi_pos w).ne']

private theorem value_two (m : ℝ) :
    value 2 m = Real.sqrt m / (2 * Real.sqrt Real.pi) := by
  have hgamma : Real.Gamma (2 : ℝ) = 1 := by simp
  have hgamma' : Real.Gamma (3 / 2) = 1 / 2 * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (s := 1 / 2) (by norm_num), Real.Gamma_one_half_eq]
  have hnorm : normalization (2 : ℝ) = Real.pi / 4 := by
    unfold normalization gammaRatio
    norm_num only [sub_self, show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num,
      show (2 * (2 : ℝ) - 1) / (2 * 2 - 2) = 3 / 2 by norm_num,
      show (2 : ℝ) ^ 2 / (2 * 2 - 2) = 2 by norm_num]
    rw [hgamma', hgamma, ← Real.sqrt_eq_rpow]
    nlinarith [Real.sq_sqrt Real.pi_nonneg]
  have hball : ballVolume (2 : ℝ) = Real.pi := by
    unfold ballVolume
    norm_num [hgamma, Real.rpow_one]
  rw [← value_eq_cutoff (d := 2) (by norm_num), normalization_mul_cutoff (by norm_num),
    hnorm, hball, show 1 - 1 / (2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_nonneg, show Real.sqrt 4 = 2 by norm_num]
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos_of_pos Real.pi_pos
  calc
    _ = Real.sqrt Real.pi / 2 * Real.sqrt m / (Real.sqrt Real.pi) ^ 2 := by
      rw [Real.sq_sqrt Real.pi_nonneg]
    _ = _ := by field_simp [hp.ne']

theorem OMA.solution : type_of% @OMA.S_mo_501476.main := by
  intro n hn m hm
  let d : ℝ := n
  let A : ℝ := normalization d
  let c : ℝ := coefficient d m
  let R : ℝ := cutoff d m
  have hd : 2 ≤ d := by
    change (2 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hd0 : 0 < d := by linarith
  have he : 0 < d - 1 := by linarith
  have hA : 0 < A := normalization_pos hd
  have hmA : 0 < m / A := div_pos hm hA
  have hc_eq : c = (m / A) ^ (1 - 1 / d) := by
    change A ^ (1 / d - 1) * m ^ (1 - 1 / d) = _
    rw [Real.div_rpow hm.le hA.le, show 1 / d - 1 = -(1 - 1 / d) by ring,
      Real.rpow_neg hA.le]
    ring
  have hR_eq : R = (m / A) ^ (1 / d) := by
    change A ^ (-(1 / d)) * m ^ (1 / d) = _
    rw [Real.div_rpow hm.le hA.le, Real.rpow_neg hA.le]
    ring
  have hc : 0 < c := by rw [hc_eq]; exact Real.rpow_pos_of_pos hmA _
  have hR : 0 < R := by rw [hR_eq]; exact Real.rpow_pos_of_pos hmA _
  have hRc : R ^ (d - 1) = c := by
    rw [hR_eq, hc_eq, ← Real.rpow_mul hmA.le]
    congr 1
    field_simp
  have hcvol : c ^ (d / (d - 1)) = m / A := by
    rw [hc_eq, ← Real.rpow_mul hmA.le,
      show (1 - 1 / d) * (d / (d - 1)) = 1 by field_simp, Real.rpow_one]
  have hckernel : c⁻¹ ^ (1 - d / (d - 1)) = R := by
    rw [Real.inv_rpow hc.le, ← Real.rpow_neg hc.le, hc_eq, ← Real.rpow_mul hmA.le, hR_eq]
    congr 1
    field_simp
    ring
  have hset : symmetrizedSet n m = region n c := by
    ext x
    change (radialPower n x < x.1 * c ∧ 0 ≤ x.1 ∧ x.1 ≤ R) ↔ x ∈ region n c
    refine ⟨fun h ↦ h.1, fun hx ↦ ?_⟩
    have ht := region_fst_pos hc hx
    have hlt := region_fst_power_lt hc hx
    change x.1 ^ (d - 1) < c at hlt
    rw [← hRc] at hlt
    exact ⟨hx, ht.le, ((Real.rpow_lt_rpow_iff ht.le hR.le he).mp hlt).le⟩
  rw [hset]
  refine ⟨?_, ?_, ?_⟩
  · have hk := kernel_region_integral n hn (inv_pos.mpr hc)
    change (∫ x in region n (c⁻¹)⁻¹, kernel n x) = d * A * (c⁻¹) ^ (1 - d / (d - 1)) at hk
    rw [inv_inv, hckernel] at hk
    have hB : 0 < ballVolume d :=
      div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith))
    change (1 / (d * ballVolume d)) * (∫ x in region n c, kernel n x) = value d m
    rw [hk, ← value_eq_cutoff hd]
    change (1 / (d * ballVolume d)) * (d * A * R) = A * R / ballVolume d
    field_simp [hd0.ne', hB.ne']
  · have hv := volume_region n hn hc
    change volume (region n c) = ENNReal.ofReal (A * c ^ (d / (d - 1))) at hv
    rw [hv, hcvol, mul_div_cancel₀ _ hA.ne']
  · intro h
    subst n
    exact value_two m
