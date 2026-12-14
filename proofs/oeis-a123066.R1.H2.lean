import OMAReductions.R_oeis_a123066_R1

-- Step oeis-a123066.R1.H2 of reduction oeis-a123066.R1.
-- The body below is the ACCEPTED root proof proofs/oeis-a123066.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_oeis_a123066, which the reduction imports); and its final theorem is renamed (OMA.solution -> oma_root_main_oeis_a123066).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

namespace OMA.X_oeis_a123066

open Finset PowerSeries

abbrev IPS := PowerSeries ℤ

noncomputable def negBinom (b : ℕ) : IPS :=
  (invOneSubPow ℤ b).val

lemma inv_negBinom (b : ℕ) : negBinom b * (1 - X) ^ b = 1 := by
  rw [negBinom, ← invOneSubPow_inv_eq_one_sub_pow]
  exact (invOneSubPow ℤ b).val_inv

lemma coeff_negBinom_nonneg (b n : ℕ) : 0 ≤ coeff n (negBinom b) := by
  cases b with
  | zero => simp [negBinom, invOneSubPow_zero, coeff_one]; split <;> omega
  | succ b => simp [negBinom, invOneSubPow_val_succ_eq_mk_add_choose]

lemma coeff_zero_negBinom (b : ℕ) : coeff 0 (negBinom b) = 1 := by
  cases b with
  | zero => simp [negBinom, invOneSubPow_zero, coeff_one]
  | succ b => simp [negBinom, invOneSubPow_val_succ_eq_mk_add_choose]

noncomputable def cancelFirst (b : ℕ) : IPS :=
  (1 - C (b : ℤ) * X) * negBinom b

lemma coeff_zero_cancelFirst (b : ℕ) : coeff 0 (cancelFirst b) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply]
  simp [cancelFirst, ← coeff_zero_eq_constantCoeff_apply (φ := negBinom b), coeff_zero_negBinom]

lemma choose_next_le (b n : ℕ) :
    (b + (n + 1)).choose b ≤ (b + 1) * (b + n).choose b := by
  have heq := Nat.choose_mul_succ_eq (b + n) b
  have hsub : b + n + 1 - b = n + 1 := by omega
  rw [hsub] at heq
  have := Nat.mul_le_mul_right ((b + n).choose b)
    (show b + n + 1 ≤ (b + 1) * (n + 1) by nlinarith)
  apply Nat.le_of_mul_le_mul_right (c := n + 1) _ (by omega)
  rw [← Nat.add_assoc, ← heq]
  rwa [mul_comm ((b + n).choose b), mul_right_comm]

lemma coeff_cancelFirst_succ (b n : ℕ) :
    coeff (n + 1) (cancelFirst (b + 1)) =
      ((b + (n + 1)).choose b : ℤ) - (b + 1 : ℤ) * ((b + n).choose b : ℤ) := by
  rw [cancelFirst, sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul]
  have hX : coeff (n + 1) (X * negBinom (b + 1)) = coeff n (negBinom (b + 1)) := by
    simpa only [pow_one] using coeff_X_pow_mul (negBinom (b + 1)) 1 n
  rw [hX]
  simp [negBinom, invOneSubPow_val_succ_eq_mk_add_choose]

lemma coeff_one_cancelFirst (b : ℕ) : coeff 1 (cancelFirst b) = 0 := by
  cases b with
  | zero => simp [cancelFirst, negBinom, invOneSubPow_zero, coeff_one]
  | succ b =>
    rw [show 1 = 0 + 1 by omega, coeff_cancelFirst_succ]
    simp [Nat.choose_succ_self_right]

lemma coeff_cancelFirst_nonpos (b n : ℕ) (hn : 0 < n) :
    coeff n (cancelFirst b) ≤ 0 := by
  cases b with
  | zero => simp [cancelFirst, negBinom, invOneSubPow_zero, coeff_one, hn.ne']
  | succ b =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [coeff_cancelFirst_succ, sub_nonpos]
    exact_mod_cast choose_next_le b n

lemma correctSeries (k : ℕ) (R : IPS) (h0 : coeff 0 R = 1)
    (hz : ∀ j, 0 < j → j ≤ k → coeff j R = 0)
    (hn : ∀ j, 0 < j → coeff j R ≤ 0) :
    ∃ b : ℕ, ∃ S : IPS, R = (1 - X ^ (k + 1)) ^ b * S ∧
      coeff 0 S = 1 ∧ (∀ j, 0 < j → j ≤ k + 1 → coeff j S = 0) ∧
      ∀ j, 0 < j → coeff j S ≤ 0 := by
  let d := k + 1
  have hd : d ≠ 0 := by omega
  let b := (-coeff d R).toNat
  have hb : (b : ℤ) = -coeff d R := Int.toNat_of_nonneg (neg_nonneg.mpr (hn d (by omega)))
  let e := expand (R := ℤ) d hd
  let V := e (negBinom b)
  let T := e (1 - C (b : ℤ) * X)
  let U := R - T
  have hT (j : ℕ) : coeff j T = (if j = 0 then 1 else 0) -
      (if j = d then (b : ℤ) else 0) := by
    change coeff j (e (1 - C (b : ℤ) * X)) = _
    rw [map_sub, map_one, map_mul, show e (C (b : ℤ)) = C (b : ℤ) by simp [e],
      show e X = X ^ d by simp [e], map_sub, coeff_one, coeff_C_mul_X_pow]
  have hU (j : ℕ) : coeff j U ≤ 0 := by
    rcases eq_or_ne j 0 with rfl | hj
    · change coeff 0 (R - T) ≤ 0
      rw [map_sub, h0, hT]; simp [hd.symm]
    by_cases hjd : j = d
    · subst j
      simp [U, hT, hd, hb]
    simpa [U, hT, hj, hjd] using hn j (Nat.pos_of_ne_zero hj)
  have hUz (j : ℕ) (hj : j ≤ d) : coeff j U = 0 := by
    rcases eq_or_ne j 0 with rfl | hj0
    · change coeff 0 (R - T) = 0
      rw [map_sub, h0, hT]; simp [hd.symm]
    rcases eq_or_ne j d with rfl | hjd
    · simp [U, hT, hd, hb]
    simp [U, hT, hj0, hjd, hz j (Nat.pos_of_ne_zero hj0) (by omega)]
  have hV (j : ℕ) : 0 ≤ coeff j V := by
    simp only [V, e, coeff_expand]
    split
    · exact coeff_negBinom_nonneg _ _
    · rfl
  have hUV (j : ℕ) : coeff j (U * V) ≤ 0 := by
    rw [coeff_mul]
    exact sum_nonpos fun p _ ↦ mul_nonpos_of_nonpos_of_nonneg (hU _) (hV _)
  have hUVz (j : ℕ) (hj : j ≤ d) : coeff j (U * V) = 0 := by
    rw [coeff_mul]
    apply sum_eq_zero
    intro p hp
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [hUz p.1 (by omega), zero_mul]
  refine ⟨b, R * V, ?_, ?_, ?_, ?_⟩
  · have heq := congrArg e (inv_negBinom b)
    simp only [map_mul, map_pow, map_sub, map_one, e, expand_X] at heq
    change V * (1 - X ^ d) ^ b = 1 at heq
    rw [mul_left_comm, mul_comm ((1 - X ^ d) ^ b), heq, mul_one]
  all_goals rw [show R * V = e (cancelFirst b) + U * V by
    rw [cancelFirst, map_mul]
    change R * V = T * V + (R - T) * V
    ring]
  · rw [map_add, hUVz 0 (by omega)]
    simp [e, coeff_expand, coeff_zero_cancelFirst, -coeff_zero_eq_constantCoeff]
  · intro j hj hjd
    change j ≤ d at hjd
    rw [map_add, hUVz j hjd, add_zero]
    simp only [e, coeff_expand]
    split_ifs with h
    · have : j / d = 1 := by
        obtain ⟨t, ht⟩ := h
        have h1 : 0 < t := by by_contra! hc; simp [Nat.eq_zero_of_le_zero hc] at ht; omega
        have h2 : t ≤ 1 := by nlinarith
        rw [show t = 1 by omega, mul_one] at ht
        rw [ht, Nat.div_self (Nat.pos_of_ne_zero hd)]
      rw [this, coeff_one_cancelFirst]
    · rfl
  · intro j hj
    rw [map_add]
    apply add_nonpos _ (hUV j)
    simp only [e, coeff_expand]
    split_ifs with h
    · exact coeff_cancelFirst_nonpos _ _ (Nat.div_pos (Nat.le_of_dvd hj h) (by omega))
    · rfl


lemma factorSeries (k : ℕ) :
    ∃ a : ℕ → ℕ, ∃ R : IPS,
      1 - C (2 : ℤ) * X =
          (1 - X) * (∏ j ∈ range k, (1 - X ^ (j + 1)) ^ a j) * R ∧
      coeff 0 R = 1 ∧ (∀ j, 0 < j → j ≤ k → coeff j R = 0) ∧
      ∀ j, 0 < j → coeff j R ≤ 0 := by
  induction k with
  | zero =>
    let R := (1 - C (2 : ℤ) * X) * negBinom 1
    have hR : (1 - X) * R = 1 - C (2 : ℤ) * X := by
      have h := inv_negBinom 1
      rw [pow_one] at h
      dsimp [R]
      rw [mul_comm, mul_assoc, h, mul_one]
    have hRw : R = PowerSeries.mk (fun n ↦ if n = 0 then (1 : ℤ) else -1) := by
      apply PowerSeries.ext
      intro n
      change coeff n ((1 - C (2 : ℤ) * X) * negBinom 1) = _
      rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul]
      cases n with
      | zero =>
        simp [coeff_zero_negBinom]
      | succ n =>
        rw [coeff_succ_X_mul]
        simp [negBinom, invOneSubPow_val_succ_eq_mk_add_choose]
    refine ⟨fun _ ↦ 0, R, ?_, ?_, ?_, ?_⟩
    · simpa using hR.symm
    · simpa [hRw, -coeff_zero_eq_constantCoeff]
    · omega
    · intro j hj
      simp [hRw, hj.ne']
  | succ k ih =>
    obtain ⟨a, R, hR, h0, hz, hn⟩ := ih
    obtain ⟨b, S, hS, hS0, hSz, hSn⟩ := correctSeries k R h0 hz hn
    refine ⟨fun j ↦ if j = k then b else a j, S, ?_, hS0, hSz, hSn⟩
    rw [prod_range_succ]
    simp only [if_pos rfl]
    have heq : (∏ i ∈ range k, (1 - X ^ (i + 1) : IPS) ^ (if i = k then b else a i)) =
        ∏ i ∈ range k, (1 - X ^ (i + 1) : IPS) ^ a i := by
      apply prod_congr rfl
      intro i hi
      rw [if_neg (mem_range.mp hi).ne]
    rw [heq, hR, hS]
    ac_rfl

lemma factorPolyInt (k : ℕ) :
    ∃ a : ℕ → ℕ, ∃ P : Polynomial ℤ, (1 - 2 * Polynomial.X) -
      (1 - Polynomial.X) * (∏ j ∈ range k, (1 - Polynomial.X ^ (j + 1)) ^ a j) =
        Polynomial.X ^ (k + 1) * P := by
  obtain ⟨a, R, hR, h0, hz, _⟩ := factorSeries k
  refine ⟨a, ?_⟩
  rw [← dvd_def, Polynomial.X_pow_dvd_iff]
  let f : Polynomial ℤ := (1 - 2 * Polynomial.X) -
      (1 - Polynomial.X) * (∏ j ∈ range k, (1 - Polynomial.X ^ (j + 1)) ^ a j)
  change ∀ n < k + 1, f.coeff n = 0
  have hcast : (f : IPS) =
      ((1 - X) * (∏ j ∈ range k, (1 - X ^ (j + 1)) ^ a j)) * (R - 1) := by
    change Polynomial.coeToPowerSeries.ringHom f = _
    simp only [f, map_sub, map_one, map_mul, map_ofNat, map_prod, map_pow,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    rw [← show PowerSeries.C (2 : ℤ) = 2 by simp, hR, mul_sub, mul_one]
  intro n hn
  rw [← Polynomial.coeff_coe, hcast, PowerSeries.coeff_mul]
  apply sum_eq_zero
  intro p hp
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [map_sub, PowerSeries.coeff_one]
  by_cases h : p.2 = 0
  · simp [h, h0]
  · simp [h, hz p.2 (Nat.pos_of_ne_zero h) (by omega)]

lemma factorPoly (k : ℕ) :
    ∃ a : ℕ → ℕ, ∃ P : Polynomial ℂ, (1 - 2 * Polynomial.X) -
      (1 - Polynomial.X) * (∏ j ∈ range k, (1 - Polynomial.X ^ (j + 1)) ^ a j) =
        Polynomial.X ^ (k + 1) * P := by
  obtain ⟨a, P, hP⟩ := factorPolyInt k
  refine ⟨a, P.map (Int.castRingHom ℂ), ?_⟩
  have h := congrArg (Polynomial.mapRingHom (Int.castRingHom ℂ)) hP
  have hmap (f : Polynomial ℤ) :
      Polynomial.mapRingHom (Int.castRingHom ℂ) f = f.map (Int.castRingHom ℂ) := rfl
  simp only [map_sub, map_mul, map_prod, map_pow, map_one, map_ofNat] at h
  simp only [hmap, Polynomial.map_X] at h
  exact h

end OMA.X_oeis_a123066

namespace OMA.X_oeis_a123066

open Set Filter Finset
open scoped Topology ComplexOrder
open Complex

lemma logMul_iterate (a : ℕ → ℂ) (k n : ℕ) :
    (LSeries.logMul^[k] a) n = (Complex.log n) ^ k * a n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', LSeries.logMul, ih]
    ring

set_option maxHeartbeats 800000 in
lemma landauTaylor (a : ℕ → ℂ) (ha : 0 ≤ a) {x y : ℝ} (hxy : y ≤ x)
    (hx : LSeries.abscissaOfAbsConv a < x) (f : ℂ → ℂ)
    (hf : ∀ k, iteratedDeriv k f (x : ℂ) = iteratedDeriv k (LSeries a) (x : ℂ))
    (ht : Summable (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ •
      ((y : ℂ) - (x : ℂ)) ^ k • iteratedDeriv k f (x : ℂ))) :
    LSeriesSummable a (y : ℂ) := by
  let u (n : ℕ) : ℝ := (LSeries.term a (x : ℂ) n).re
  have hu (n : ℕ) : 0 ≤ u n := by
    exact (Complex.nonneg_iff.mp (LSeries.term_nonneg (ha n) x)).1
  let v (k n : ℕ) : ℝ := (Real.log n * (x - y)) ^ k / k.factorial * u n
  have hv (k n : ℕ) : 0 ≤ v k n := by
    dsimp [v]
    positivity [Real.log_natCast_nonneg n, sub_nonneg.mpr hxy, hu n]
  have hTerm (k n : ℕ) :
      (LSeries.term (LSeries.logMul^[k] a) (x : ℂ) n).re =
        (Real.log n) ^ k * u n := by
    by_cases hn : n = 0
    · simp [hn, u]
    simp only [u, LSeries.term_def, hn, if_false, logMul_iterate,
      ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n),
      ← Complex.ofReal_pow]
    rw [mul_div_assoc, Complex.re_ofReal_mul]
  have hsummable (k : ℕ) :
      Summable (LSeries.term (LSeries.logMul^[k] a) (x : ℂ)) := by
    apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
    simpa using hx
  have hv_eq (k n : ℕ) : v k n =
      ((x - y) ^ k / k.factorial) * (LSeries.term (LSeries.logMul^[k] a) (x : ℂ) n).re := by
    simp only [hTerm, v, mul_pow]
    ring
  have hrows (k : ℕ) : Summable (fun n : ℕ ↦ v k n) := by
    simp_rw [hv_eq]
    exact ((hsummable k).map Complex.reCLM Complex.reCLM.continuous).mul_left _
  have hrow (k : ℕ) : ∑' n, v k n =
      ((k.factorial : ℂ)⁻¹ • ((y : ℂ) - (x : ℂ)) ^ k • iteratedDeriv k f (x : ℂ)).re := by
    rw [hf, LSeries_iteratedDeriv k (by simpa using hx), LSeries, smul_eq_mul, smul_eq_mul]
    rw [← mul_assoc (((y : ℂ) - (x : ℂ)) ^ k), ← mul_pow]
    rw [show ((y : ℂ) - (x : ℂ)) * (-1) = ((x - y : ℝ) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
      ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_tsum (hsummable k), ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [hv_eq]
    ring
  have hrowsum : Summable (fun k ↦ ∑' n, v k n) := by
    simp_rw [hrow]
    exact ht.map Complex.reCLM Complex.reCLM.continuous
  have htotal : Summable (fun p : ℕ × ℕ ↦ v p.1 p.2) :=
    (summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦ v p.1 p.2)
      (fun p ↦ hv p.1 p.2)).mpr ⟨hrows, hrowsum⟩
  have hswap : Summable (fun p : ℕ × ℕ ↦ v p.2 p.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr htotal
  have hcol : Summable (fun n : ℕ ↦ ∑' k : ℕ, v k n) :=
    ((summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦ v p.2 p.1)
      (fun p ↦ hv p.2 p.1)).mp hswap).2
  have hcolsum (n : ℕ) : ∑' k, v k n = ‖LSeries.term a (y : ℂ) n‖ := by
    rw [show (fun k ↦ v k n) = fun k ↦
      ((Real.log n * (x - y)) ^ k / k.factorial) * u n by rfl, tsum_mul_right,
      ← congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) _, ← Real.exp_eq_exp_ℝ,
      ← Complex.re_eq_norm.mpr (LSeries.term_nonneg (ha n) y)]
    by_cases hn : n = 0
    · simp [hn, u]
    have hreal (r : ℝ) :
        LSeries.term a (r : ℂ) n = a n * (Real.exp (-Real.log n * r) : ℂ) := by
      rw [LSeries.term_def, if_neg hn, div_eq_mul_inv, ← Complex.cpow_neg,
        ← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
        Real.rpow_def_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn), mul_neg, neg_mul]
    dsimp [u]
    rw [hreal x, hreal y, mul_comm (a n), Complex.re_ofReal_mul,
      mul_comm (a n), Complex.re_ofReal_mul, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hnorm : Summable (fun n : ℕ ↦ ‖LSeries.term a (y : ℂ) n‖) := hcol.congr hcolsum
  exact hnorm.of_norm


lemma landauLocal (a : ℕ → ℂ) (ha : 0 ≤ a) {x r : ℝ}
    (hx : LSeries.abscissaOfAbsConv a = x) (hr : 0 < r) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (x : ℂ) r))
    (he : ∀ s ∈ Metric.ball (x : ℂ) r, x < s.re → f s = LSeries a s) : False := by
  let c := x + r / 4
  let y := x - r / 4
  have hc : x < c := by dsimp [c]; linarith
  have hyc : y ≤ c := by dsimp [c, y]; linarith
  have hcb : (c : ℂ) ∈ Metric.ball (x : ℂ) r := by
    rw [Metric.mem_ball, Complex.isometry_ofReal.dist_eq]
    rw [Real.dist_eq, show c - x = r / 4 by dsimp [c]; ring, abs_of_pos (by positivity)]
    linarith
  have hc' : LSeries.abscissaOfAbsConv a < c := by
    rw [hx]
    exact_mod_cast hc
  have hball : Metric.ball (c : ℂ) (3 * r / 4) ⊆ Metric.ball (x : ℂ) r := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    have hd : dist (c : ℂ) (x : ℂ) = r / 4 := by
      rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq, show c - x = r / 4 by dsimp [c]; ring, abs_of_pos (by positivity)]
    linarith [dist_triangle z (c : ℂ) (x : ℂ)]
  have hyb : (y : ℂ) ∈ Metric.ball (c : ℂ) (3 * r / 4) := by
    rw [Metric.mem_ball, Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hyc)]
    dsimp [y, c]
    linarith
  have hloc : f =ᶠ[𝓝 (c : ℂ)] LSeries a := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hcb,
      ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (show (c : ℂ) ∈ {s : ℂ | x < s.re} by simpa))]
      with z hz hz'
    exact he z hz hz'
  have ht := (Complex.hasSum_taylorSeries_on_ball (hf.mono hball) hyb).summable
  have hsum := landauTaylor a ha hyc hc' f (fun k ↦ hloc.iteratedDeriv_eq k) ht
  have hle : (x : EReal) ≤ (y : EReal) := by
    simpa [hx] using hsum.abscissaOfAbsConv_le
  have : x ≤ y := by exact_mod_cast hle
  dsimp [y] at this
  linarith

end OMA.X_oeis_a123066

namespace OMA.X_oeis_a123066

open Set Filter Finset MeasureTheory
open scoped Topology ComplexOrder Interval
open Complex

lemma cpow_norm {x : ℝ} (hx : 0 < x) (z : ℂ) :
    ‖(x : ℂ) ^ z‖ = x ^ z.re :=
  norm_cpow_eq_rpow_re_of_pos hx z

lemma cpow_diff_bound {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) {z : ℂ}
    (hz : z.re ≤ 1) :
    ‖(x : ℂ) ^ z - (a : ℂ) ^ z‖ ≤ ‖z‖ * a ^ (z.re - 1) * (x - a) := by
  by_cases h : z = 0
  · simp [h]
  refine norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t : ℝ ↦ (t : ℂ) ^ z) (f' := fun t : ℝ ↦ z * (t : ℂ) ^ (z - 1))
    (a := a) (b := x) ?_ ?_ x (right_mem_Icc.mpr hx)
  · intro t ht
    exact (hasDerivAt_ofReal_cpow_const (ha.trans_le ht.1).ne' h).hasDerivWithinAt
  · intro t ht
    rw [norm_mul, cpow_norm (ha.trans_le ht.1), sub_re, one_re]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha ht.1 (by linarith)) (norm_nonneg z)

noncomputable def kernel (n : ℕ) (s : ℂ) : ℂ :=
  ((n + 1 : ℝ) ^ (-s : ℂ) - (((n + 1 : ℝ) + 1 : ℝ) : ℂ) ^ (-s : ℂ)) / s

lemma kernel_integral (n : ℕ) {s : ℂ} (hs : s ≠ 0) :
    kernel n s = ∫ x : ℝ in (n + 1 : ℝ)..(n + 1 + 1 : ℝ), (x : ℂ) ^ (-(s + 1)) := by
  rw [integral_cpow]
  · rw [show -(s + 1) + 1 = -s by ring]
    simp [kernel, div_neg, sub_div]
  · right
    refine ⟨?_, ?_⟩
    · intro h
      apply hs
      linear_combination -h
    · rw [Set.uIcc_of_le (by linarith)]
      intro h
      linarith [h.1, Nat.cast_nonneg (α := ℝ) n]

lemma kernel_norm_le (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖kernel n s‖ ≤ (n + 1 : ℝ) ^ (-(s.re + 1)) := by
  rw [kernel_integral n (ne_zero_of_re_pos hs)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x : ℝ ↦ (x : ℂ) ^ (-(s + 1))) (a := (n + 1 : ℝ)) (b := n + 1 + 1)
    (C := (n + 1 : ℝ) ^ (-(s.re + 1))) (by
      intro x hx
      rw [uIoc_of_le (by linarith)] at hx
      rw [cpow_norm (by linarith [hx.1]), neg_re, add_re, one_re]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hx.1.le (by linarith))
  simpa using h

lemma kernel_diff_bound (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖kernel n s - (((n + 1 : ℝ) : ℂ) ^ (-(s + 1)))‖ ≤
      ‖s + 1‖ * (n + 1 : ℝ) ^ (-(s.re + 2)) := by
  let t : ℝ := n + 1
  have ht : 0 < t := by dsimp [t]; positivity
  change ‖kernel n s - (t : ℂ) ^ (-(s + 1))‖ ≤ _
  rw [kernel_integral n (ne_zero_of_re_pos hs)]
  change ‖(∫ x : ℝ in t..(t+1), (x : ℂ) ^ (-(s + 1))) -
    (t : ℂ) ^ (-(s + 1))‖ ≤ ‖s+1‖ * t ^ (-(s.re+2))
  have hcont : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (-(s + 1))) [[t, t + 1]] := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact (continuousAt_ofReal_cpow_const _ _ (.inr (ht.trans_le hx.1).ne')).continuousWithinAt
  have heq : (∫ _ : ℝ in t..(t+1), (t : ℂ) ^ (-(s+1))) =
      (t : ℂ) ^ (-(s+1)) := by simp
  rw [← heq, ← intervalIntegral.integral_sub hcont.intervalIntegrable intervalIntegrable_const]
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x : ℝ ↦ (x : ℂ) ^ (-(s+1)) - (t : ℂ) ^ (-(s+1))) (a := t) (b := t + 1)
    (C := ‖s + 1‖ * t ^ (-(s.re + 2))) (by
      intro x hx
      rw [uIoc_of_le (by linarith)] at hx
      refine (cpow_diff_bound ht hx.1.le (z := -(s + 1)) (by simpa using (by linarith : -(s.re + 1) ≤ 1))).trans ?_
      rw [norm_neg, neg_re, add_re, one_re, show -(s.re + 1) - 1 = -(s.re + 2) by ring]
      exact mul_le_of_le_one_right (by positivity) (by linarith [hx.2]))
  simpa using hn

lemma kernel_differentiableOn :
    ∀ n, DifferentiableOn ℂ (kernel n) {s : ℂ | 0 < s.re} := by
  intro n s hs
  have hne : s ≠ 0 := ne_zero_of_re_pos hs
  apply DifferentiableAt.differentiableWithinAt
  have h₁ : ((n + 1 : ℝ) : ℂ) ≠ 0 := by positivity
  have h₂ : ((n + 1 + 1 : ℝ) : ℂ) ≠ 0 := by positivity
  have hd : DifferentiableAt ℂ (fun z : ℂ ↦ -z) s := differentiable_neg.differentiableAt
  exact ((hd.const_cpow (.inl h₁)).sub (hd.const_cpow (.inl h₂))).div
    differentiableAt_id hne

noncomputable def mellinErr (A : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, A (n + 1) * (kernel n s - ((n + 1 : ℝ) : ℂ) ^ (-(s + 1)))

set_option maxHeartbeats 1200000 in
lemma mellinErr_diff (A : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ n, ‖A n‖ ≤ C * n) :
    DifferentiableOn ℂ (mellinErr A) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  obtain ⟨δ, hδ, hd⟩ := exists_between hs'
  let U := {z : ℂ | δ < z.re} ∩ Metric.ball (0 : ℂ) (‖s‖ + 1)
  have hU : IsOpen U := (continuous_re.isOpen_preimage _ isOpen_Ioi).inter Metric.isOpen_ball
  have hsU : s ∈ U := ⟨hd, by simpa [mem_ball_iff_norm] using lt_add_one ‖s‖⟩
  apply DifferentiableAt.differentiableWithinAt
  apply (Complex.differentiableOn_tsum_of_summable_norm
    (u := fun n : ℕ ↦ (C * (‖s‖ + 2)) * (n + 1 : ℝ) ^ (-(δ + 1))) _ _ hU _).differentiableAt
    (hU.mem_nhds hsU)
  · apply Summable.mul_left
    have h : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(δ + 1))) :=
      Real.summable_nat_rpow.mpr (by linarith)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (h.comp_injective (i := fun n : ℕ ↦ n+1) (by intro n m h; exact Nat.add_right_cancel h))
  · intro n
    refine ((kernel_differentiableOn n).mono (show U ⊆ _ from fun z hz ↦ hδ.trans hz.1)
      |>.sub ?_).const_mul _
    have h : Differentiable ℂ (fun z : ℂ ↦ -(z + 1)) := by fun_prop
    exact (h.const_cpow (.inl (by positivity : ((n + 1 : ℝ) : ℂ) ≠ 0))).differentiableOn
  · intro n z hz
    have hz₁ : 0 < z.re := hδ.trans hz.1
    have hz₂ : ‖z + 1‖ ≤ ‖s‖ + 2 := by
      have hz' := (show ‖z‖ < ‖s‖ + 1 by simpa [mem_ball_iff_norm] using hz.2)
      linarith [norm_add_le z (1 : ℂ), norm_one (α := ℂ)]
    rw [norm_mul]
    calc
      _ ≤ (C * (n + 1 : ℝ)) * (‖z + 1‖ * (n + 1 : ℝ) ^ (-(z.re + 2))) :=
        mul_le_mul (by simpa using hA (n + 1)) (kernel_diff_bound n hz₁)
          (norm_nonneg _) (by positivity)
      _ ≤ (C * (n + 1 : ℝ)) * ((‖s‖ + 2) * (n + 1 : ℝ) ^ (-(δ + 2))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hz₂ ?_ (by positivity) (by positivity)) (by positivity)
        have hh : δ < z.re := hz.1
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (by linarith)
      _ = _ := by
        have heq : (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-(δ + 2)) =
            (n + 1 : ℝ) ^ (-(δ + 1)) := by
          conv_lhs => enter [1]; rw [← Real.rpow_one (n + 1 : ℝ)]
          rw [← Real.rpow_add (by positivity)]
          congr 1
          ring
        rw [← heq]
        ring

end OMA.X_oeis_a123066

namespace OMA.X_oeis_a123066

open Set Filter Finset
open scoped Topology
open Complex

noncomputable def chi (n : ℕ) : ℂ :=
  if n = 0 then 0 else (-1) ^ n.primeFactors.card

lemma chi_zero : chi 0 = 0 := by simp [chi]

lemma chi_one : chi 1 = 1 := by simp [chi]

lemma chi_norm_le (n : ℕ) : ‖chi n‖ ≤ 1 := by
  by_cases hn : n = 0 <;> simp [chi, hn]

lemma chi_prime_pow (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) :
    chi (p ^ k) = -1 := by
  simp [chi, hp.ne_zero, Nat.primeFactors_prime_pow hk hp]

lemma chi_mul {m n : ℕ} (h : m.Coprime n) : chi (m * n) = chi m * chi n := by
  by_cases hm : m = 0
  · simp [hm, chi_zero]
  by_cases hn : n = 0
  · simp [hn, chi_zero]
  rw [chi, if_neg (mul_ne_zero hm hn), Nat.primeFactors_mul hm hn,
    card_union_of_disjoint h.disjoint_primeFactors, pow_add]
  simp [chi, hm, hn]

noncomputable def q (p : ℕ) (s : ℂ) : ℂ :=
  Complex.exp (-(Real.log p : ℂ) * s)

lemma q_eq_cpow {p : ℕ} (hp : p ≠ 0) (s : ℂ) : q p s = (p : ℂ) ^ (-s) := by
  rw [q, Complex.cpow_def_of_ne_zero (by exact_mod_cast hp), ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg p)]
  ring_nf

lemma q_norm {p : ℕ} (hp : 0 < p) (s : ℂ) : ‖q p s‖ = (p : ℝ) ^ (-s.re) := by
  rw [q, Complex.norm_exp, neg_mul, neg_re, Complex.re_ofReal_mul,
    Real.rpow_def_of_pos (by exact_mod_cast hp)]
  ring_nf

lemma q_prime_norm_lt_one (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    ‖q p s‖ < 1 := by
  rw [q_norm p.property.pos]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.property.one_lt) (by linarith)

lemma q_pow (p j : ℕ) (s : ℂ) : q p s ^ j = q p ((j : ℂ) * s) := by
  rw [q, q, ← Complex.exp_nat_mul]
  ring_nf

lemma chi_euler {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (1 - 2 * q p s) / (1 - q p s)) (LSeries chi s) := by
  let u := riemannZetaSummandHom (ne_zero_of_one_lt_re hs)
  let f : ℕ → ℂ := fun n ↦ chi n * u n
  have hsum : Summable (fun n ↦ ‖f n‖) := by
    apply (summable_riemannZetaSummand hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    intro n
    rw [show f n = chi n * u n by rfl, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (chi_norm_le n)
  have hf₁ : f 1 = 1 := by simp [f, chi_one]
  have hf₀ : f 0 = 0 := by simp [f]
  have hfm (m n : ℕ) (h : m.Coprime n) : f (m * n) = f m * f n := by
    simp only [f, chi_mul h, map_mul]
    ring
  have hprod := EulerProduct.eulerProduct_hasProd hf₁ (fun {m n} ↦ hfm m n) hsum hf₀
  have heq : (∑' n, f n) = LSeries chi s := by
    rw [LSeries]
    apply tsum_congr
    intro n
    simp only [f, u, riemannZetaSummandHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
      LSeries.term_def₀ chi_zero, mul_comm]
  rw [heq] at hprod
  convert hprod using 1
  ext p
  have hp : ((p : ℕ)).Prime := p.property
  have hq : ‖q p s‖ < 1 := q_prime_norm_lt_one p (by linarith)
  have hne : 1 - q p s ≠ 0 := by
    intro he
    have he' : q p s = 1 := (sub_eq_zero.mp he).symm
    simp [he'] at hq
  have hfu : u p = q p s := by
    exact (q_eq_cpow hp.ne_zero s).symm
  have hk (k : ℕ) : f ((p : ℕ) ^ (k + 1)) = -(q p s ^ (k + 1)) := by
    change chi ((p : ℕ) ^ (k + 1)) * u ((p : ℕ) ^ (k + 1)) = _
    rw [chi_prime_pow _ _ hp (by omega), map_pow, hfu, neg_one_mul]
  have hpow : Summable (fun e : ℕ ↦ f ((p : ℕ) ^ e)) :=
    (hsum.comp_injective (Nat.pow_right_injective hp.one_lt)).of_norm
  rw [hpow.tsum_eq_zero_add]
  simp_rw [pow_zero, hf₁, hk, pow_succ, tsum_neg, tsum_mul_right,
    tsum_geometric_of_norm_lt_one hq]
  field_simp
  ring

noncomputable def localFactor (k : ℕ) (a : ℕ → ℕ) (p : Nat.Primes) (s : ℂ) : ℂ :=
  (1 - 2 * q p s) / ((1 - q p s) * ∏ j ∈ range k, (1 - q p s ^ (j + 1)) ^ a j)

lemma localDenom_ne_zero (k : ℕ) (a : ℕ → ℕ) (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    (1 - q p s) * (∏ j ∈ range k, (1 - q p s ^ (j + 1)) ^ a j) ≠ 0 := by
  have hq := q_prime_norm_lt_one p hs
  have hnz (j : ℕ) (hj : 0 < j) : 1 - q p s ^ j ≠ 0 := by
    intro he
    have hh := congrArg norm (sub_eq_zero.mp he)
    rw [norm_one, norm_pow] at hh
    exact (pow_lt_one₀ (norm_nonneg _) hq hj.ne').ne hh.symm
  apply mul_ne_zero (by simpa using hnz 1 one_pos)
  exact prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hnz _ (by omega))

lemma localFactor_diff (k : ℕ) (a : ℕ → ℕ) (p : Nat.Primes) :
    DifferentiableOn ℂ (localFactor k a p) {s : ℂ | 0 < s.re} := by
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  have hq : DifferentiableAt ℂ (q p) s := by unfold q; fun_prop
  unfold localFactor
  refine ((differentiableAt_const (1 : ℂ)).sub (hq.const_mul 2)).div ?_ (localDenom_ne_zero k a p hs)
  exact ((differentiableAt_const (1 : ℂ)).sub hq).mul
    (DifferentiableAt.fun_finsetProd fun j _ ↦
      ((differentiableAt_const (1 : ℂ)).sub (hq.pow (j + 1))).pow (a j))

noncomputable def auxProduct (k : ℕ) (a : ℕ → ℕ) (s : ℂ) : ℂ :=
  ∏' p : Nat.Primes, localFactor k a p s

lemma auxProduct_diff (k : ℕ) (a : ℕ → ℕ) (P : Polynomial ℂ)
    (hP : (1 - 2 * Polynomial.X) - (1 - Polynomial.X) *
      (∏ j ∈ range k, (1 - Polynomial.X ^ (j + 1)) ^ a j) = Polynomial.X ^ (k + 1) * P) :
    DifferentiableOn ℂ (auxProduct k a) {s : ℂ | 1 / (k + 1 : ℝ) < s.re} := by
  let t := 1 / (k + 1 : ℝ)
  have ht : 0 < t := by positivity
  intro s hs
  obtain ⟨δ, hδ, hδs⟩ := exists_between (show t < s.re from hs)
  have hδ₀ : 0 < δ := ht.trans hδ
  let U := {z : ℂ | δ < z.re}
  have hU : IsOpen U := Complex.isOpen_re_gt δ
  have hsU : s ∈ U := hδs
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖P.eval z‖ ≤ C := by
    have hb := ((isCompact_closedBall (0 : ℂ) 1).image P.continuous.norm).bddAbove
    rcases hb with ⟨C, hC⟩
    exact ⟨C, fun z hz ↦ hC ⟨z, by simpa [mem_closedBall_iff_norm] using hz, rfl⟩⟩
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  let b : ℝ := (2 : ℝ) ^ (-δ)
  have hb₀ : 0 ≤ b := by dsimp [b]; positivity
  have hb₁ : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let D := (1 - b) * ∏ j ∈ range k, (1 - b) ^ a j
  have hD : 0 < D := mul_pos (sub_pos.mpr hb₁)
    (prod_pos fun j _ ↦ pow_pos (sub_pos.mpr hb₁) (a j))
  let u : Nat.Primes → ℝ := fun p ↦ (C / D) * (p.val : ℝ) ^ (-(δ * (k + 1)))
  have hku : 1 < δ * (k + 1 : ℝ) := (div_lt_iff₀ (by positivity)).mp hδ
  have hu : Summable u := by
    have hsum : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(δ * (k + 1 : ℝ)))) :=
      Real.summable_nat_rpow.mpr (by linarith)
    exact (hsum.comp_injective (i := fun p : Nat.Primes ↦ p.val) Subtype.val_injective).mul_left _
  have hlocal (p : Nat.Primes) (z : ℂ) (hz : z ∈ U) :
      ‖localFactor k a p z - 1‖ ≤ u p := by
    have hz₀ : 0 < z.re := hδ₀.trans hz
    let w := q p z
    let Q := (1 - w) * ∏ j ∈ range k, (1 - w ^ (j + 1)) ^ a j
    have hw : ‖w‖ ≤ b := by
      rw [show w = q p z by rfl, q_norm p.property.pos]
      exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.property.one_lt.le)
        (neg_le_neg hz.le)).trans (Real.rpow_le_rpow_of_nonpos (by norm_num)
          (by exact_mod_cast p.property.two_le) (by linarith))
    have hden (j : ℕ) (hj : 0 < j) : 1 - b ≤ ‖1 - w ^ j‖ := by
      have hwp : ‖w ^ j‖ ≤ b := by
        rw [norm_pow]
        exact (pow_le_pow_left₀ (norm_nonneg _) hw _).trans
          (by simpa using (pow_le_pow_of_le_one hb₀ hb₁.le (m := 1) (n := j) hj))
      have ht' := norm_sub_norm_le (1 : ℂ) (w ^ j)
      rw [norm_one] at ht'
      linarith
    have hQ : D ≤ ‖Q‖ := by
      simp only [Q, D, norm_mul, norm_prod, norm_pow]
      refine mul_le_mul (by simpa using hden 1 one_pos) ?_ (by positivity) (norm_nonneg _)
      exact prod_le_prod (fun _ _ ↦ by positivity) fun j _ ↦
        pow_le_pow_left₀ (by linarith) (hden (j + 1) (by omega)) _
    have hPn := congrArg (Polynomial.evalRingHom w) hP
    have hPn' : (1 - 2 * w) - Q = w ^ (k + 1) * P.eval w := by
      simp only [map_sub, map_mul, map_pow, map_prod, map_one, map_ofNat] at hPn
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X] at hPn
      exact hPn
    have hQ₀ : Q ≠ 0 := localDenom_ne_zero k a p hz₀
    change ‖(1 - 2 * w) / Q - 1‖ ≤ _
    rw [div_sub_one hQ₀, hPn', norm_div, norm_mul, norm_pow]
    have hw' : ‖w‖ ^ (k + 1) ≤ (p.val : ℝ) ^ (-(δ * (k + 1))) := by
      rw [show w = q p z by rfl, q_norm p.property.pos, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.property.one_lt.le) ?_
      push_cast
      have hh : δ ≤ z.re := le_of_lt (show δ < z.re from hz)
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ (k : ℝ) by positivity)]
    calc
      _ ≤ ((p.val : ℝ) ^ (-(δ * (k + 1))) * C) / D :=
        div_le_div_of_nonneg_left (by positivity) hD hQ |>.trans' <|
          div_le_div_of_nonneg_right (mul_le_mul hw' (hC w (hw.trans hb₁.le)) (norm_nonneg _)
            (by positivity)) (norm_nonneg _)
      _ = u p := by unfold u; ring
  have hprod := hu.hasProdLocallyUniformlyOn_one_add
    (f := fun p z ↦ localFactor k a p z - 1) hU
    (Eventually.of_forall hlocal) (fun p ↦ ((localFactor_diff k a p).mono
      (show U ⊆ _ from fun z hz ↦ hδ₀.trans hz)).continuousOn.sub continuousOn_const)
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hprod
  simp only [add_sub_cancel] at hprod
  have hd : DifferentiableOn ℂ (auxProduct k a) U := by
    apply hprod.differentiableOn ?_ hU
    exact Eventually.of_forall fun J ↦ DifferentiableOn.fun_finsetProd fun p _ ↦
      (localFactor_diff k a p).mono fun z hz ↦ hδ₀.trans hz
  exact (hd.differentiableAt (hU.mem_nhds hsU)).differentiableWithinAt

noncomputable def zetaDenom (k : ℕ) (a : ℕ → ℕ) (s : ℂ) : ℂ :=
  ∏ j ∈ range k, riemannZeta₁ ((j + 1 : ℂ) * s) ^ a j

noncomputable def zetaNumer (k : ℕ) (a : ℕ → ℕ) (s : ℂ) : ℂ :=
  ∏ j ∈ range k, ((j + 1 : ℂ) * s - 1) ^ a j

lemma zetaDenom_diff (k : ℕ) (a : ℕ → ℕ) : Differentiable ℂ (zetaDenom k a) := by
  unfold zetaDenom
  exact Differentiable.fun_finsetProd fun j _ ↦
    (differentiable_riemannZeta₁.comp (differentiable_id.const_mul _)).pow _

lemma zetaNumer_diff (k : ℕ) (a : ℕ → ℕ) : Differentiable ℂ (zetaNumer k a) := by
  unfold zetaNumer
  fun_prop


lemma auxProduct_euler (k : ℕ) (a : ℕ → ℕ) {s : ℂ} (hs : 1 < s.re) :
    auxProduct k a s = LSeries chi s *
      ∏ j ∈ range k, riemannZeta ((j + 1 : ℂ) * s) ^ a j := by
  have hζ (j : ℕ) : HasProd (fun p : Nat.Primes ↦
      ((1 - q p s ^ (j + 1))⁻¹) ^ a j) (riemannZeta ((j + 1 : ℂ) * s) ^ a j) := by
    have hj : 1 < (((j + 1 : ℂ) * s)).re := by
      simp only [Complex.mul_re, add_re, ofReal_re, natCast_re, one_re, add_im, natCast_im,
        one_im, add_zero, zero_mul, sub_zero]
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have h := (riemannZeta_eulerProduct_hasProd hj).pow (a j)
    convert h using 2 with p
    rw [q_pow, q_eq_cpow p.property.ne_zero]
    simp
  have hprod (j : ℕ) : HasProd (fun p : Nat.Primes ↦
      ∏ i ∈ range j, ((1 - q p s ^ (i + 1))⁻¹) ^ a i)
      (∏ i ∈ range j, riemannZeta ((i + 1 : ℂ) * s) ^ a i) := by
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [prod_range_succ]
      exact ih.mul (hζ j)
  have hχ := (chi_euler hs).mul (hprod k)
  have heq (p : Nat.Primes) :
      ((1 - 2 * q p s) / (1 - q p s)) *
        (∏ i ∈ range k, ((1 - q p s ^ (i + 1))⁻¹) ^ a i) =
        localFactor k a p s := by
    simp [localFactor, div_eq_mul_inv, mul_inv_rev, Finset.prod_inv_distrib, inv_pow, mul_assoc, mul_comm, mul_left_comm]
  simp_rw [heq] at hχ
  exact hχ.tprod_eq

lemma zetaDenom_identity (k : ℕ) (a : ℕ → ℕ) {s : ℂ} (hs : 1 < s.re) :
    zetaDenom k a s * LSeries chi s = zetaNumer k a s * auxProduct k a s := by
  rw [auxProduct_euler k a hs, mul_left_comm, mul_comm (LSeries chi s)]
  congr 1
  unfold zetaDenom zetaNumer
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  rw [← mul_pow]
  congr 1
  have hz : ((j + 1 : ℂ) * s) ≠ 1 := by
    intro he
    have h := congrArg Complex.re he
    simp only [mul_re, add_re, natCast_re, one_re, add_im, natCast_im, one_im, add_zero,
      zero_mul, sub_zero] at h
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  rw [riemannZeta_eq_inv_sub_mul hz]
  field_simp

lemma auxProduct_zero (k : ℕ) (a : ℕ → ℕ) (p : Nat.Primes) {s : ℂ}
    (hq : q p s = 1 / 2) : auxProduct k a s = 0 := by
  apply HasProd.tprod_eq
  apply hasProd_zero_of_exists_eq_zero
  refine ⟨p, ?_⟩
  unfold localFactor
  rw [hq]
  norm_num

end OMA.X_oeis_a123066

namespace OMA.X_oeis_a123066

open Set Filter Finset MeasureTheory Complex
open scoped Topology ComplexOrder

noncomputable def eta (s : ℂ) :=
  s * ∑' n : ℕ, kernel (2 * n) s

lemma eta_diff : DifferentiableOn ℂ eta {z : ℂ | 0 < z.re} := by
  intro s hs
  obtain ⟨δ, hδ, hδs⟩ := exists_between (show 0 < s.re from hs)
  let U := {z : ℂ | δ < z.re}
  have hU : IsOpen U := isOpen_re_gt δ
  have hsU : s ∈ U := hδs
  have hS : Summable (fun n : ℕ ↦ ((2 * n + 1 : ℕ) : ℝ) ^ (-(δ + 1))) := by
    have h : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(δ + 1))) :=
      Real.summable_nat_rpow.mpr (by linarith)
    exact h.comp_injective (i := fun n : ℕ ↦ 2*n+1) (by intro n m h; change 2 * n + 1 = 2 * m + 1 at h; omega)
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ, kernel (2 * n) z) U :=
    Complex.differentiableOn_tsum_of_summable_norm hS
      (fun n ↦ (kernel_differentiableOn _).mono fun z hz ↦ hδ.trans hz) hU
      (fun n z hz ↦ (kernel_norm_le _ (hδ.trans hz)).trans <| by
        push_cast
        refine Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) ?_
        have h : δ < z.re := hz
        linarith)
  exact ((differentiableAt_id.mul (hd.differentiableAt (hU.mem_nhds hsU)))).differentiableWithinAt

lemma kernel_pos (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < kernel n (x : ℂ) := by
  unfold kernel
  have hn : 0 < (n + 1 : ℝ) := by positivity
  rw [← ofReal_neg, ← ofReal_cpow hn.le, ← ofReal_cpow (by positivity : 0 ≤ (n + 1 + 1 : ℝ)),
    ← ofReal_sub, ← ofReal_div]
  exact (Complex.zero_lt_real.mpr <| div_pos (sub_pos.mpr
    (Real.rpow_lt_rpow_of_neg hn (by linarith) (by linarith))) hx)

lemma eta_pos {x : ℝ} (hx : 0 < x) : 0 < eta (x : ℂ) := by
  unfold eta
  have hs : Summable (fun n : ℕ ↦ ‖kernel (2 * n) (x : ℂ)‖) := by
    have ho : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(x + 1))) :=
      Real.summable_nat_rpow.mpr (by linarith)
    refine (ho.comp_injective (i := fun n : ℕ ↦ 2*n+1) (by intro n m h; change 2 * n + 1 = 2 * m + 1 at h; omega)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) ?_
    intro n
    simpa [Function.comp_def] using kernel_norm_le (2 * n) (s := (x : ℂ)) (by simpa using hx)
  exact mul_pos (Complex.zero_lt_real.mpr hx)
    (hs.of_norm.tsum_pos (fun n ↦ (kernel_pos _ hx).le) 0 (kernel_pos _ hx))

lemma eta_zeta {s : ℂ} (hs : 1 < s.re) :
    eta s = (1 - 2 * q 2 s) * riemannZeta s := by
  have hsum : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) ^ (-s)) (riemannZeta s) := by
    have h := (summable_riemannZetaSummand hs).of_norm
    have hshift := h.comp_injective (i := fun n : ℕ ↦ n+1) (by intro n m h; exact Nat.add_right_cancel h)
    change HasSum (riemannZetaSummandHom (ne_zero_of_one_lt_re hs) ∘ (fun n : ℕ ↦ n + 1))
      (riemannZeta s)
    have he := h.tsum_eq_zero_add
    rw [tsum_riemannZetaSummand hs, map_zero, zero_add] at he
    exact he.symm ▸ hshift.hasSum
  have hκ : Summable (fun n : ℕ ↦ ‖kernel (2 * n) s‖) := by
    have h : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(s.re + 1))) :=
      Real.summable_nat_rpow.mpr (by linarith)
    refine (h.comp_injective (i := fun n : ℕ ↦ 2*n+1) (by intro n m h; change 2 * n + 1 = 2 * m + 1 at h; omega)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) ?_
    intro n
    simpa [Function.comp_def] using kernel_norm_le (2*n) (s := s) (by linarith)
  have hstep (j : ℕ) :
      s * kernel (2*j) s =
        ((2*j + 1 : ℕ) : ℂ) ^ (-s) - ((2*(j+1) : ℕ) : ℂ) ^ (-s) := by
    have hs₀ : s ≠ 0 := ne_zero_of_one_lt_re hs
    rw [kernel, mul_div_cancel₀ _ hs₀]
    push_cast
    ring_nf
  have hm (j : ℕ) : ((2 * (j + 1) : ℕ) : ℂ) ^ (-s) =
      q 2 s * ((j + 1 : ℕ) : ℂ) ^ (-s) := by
    rw [q_eq_cpow (p := 2) (by norm_num)]
    exact (riemannZetaSummandHom (ne_zero_of_one_lt_re hs)).map_mul 2 (j+1)
  have hfin (j : ℕ) :
      (∑ n ∈ range j, s * kernel (2 * n) s) =
        (∑ n ∈ range (2 * j), ((n+1 : ℕ) : ℂ) ^ (-s)) -
          (2 * q 2 s) * ∑ n ∈ range j, ((n+1 : ℕ) : ℂ) ^ (-s) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, ih, hstep, show 2 * (j+1) = (2*j+1)+1 by omega,
        sum_range_succ, sum_range_succ, sum_range_succ,
        show 2*j+1+1 = 2*(j+1) by omega, hm]
      ring
  have h₁ := (hκ.of_norm.hasSum.mul_left s).tendsto_sum_nat
  have htw : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ ↦ show n ≤ 2*n by omega) tendsto_id
  have h₂ : Tendsto (fun j : ℕ ↦ (∑ n ∈ range (2 * j), ((n+1 : ℕ) : ℂ) ^ (-s)) -
      (2 * q 2 s) * ∑ n ∈ range j, ((n+1 : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (riemannZeta s - (2 * q 2 s) * riemannZeta s)) :=
    (hsum.tendsto_sum_nat.comp htw).sub (tendsto_const_nhds.mul hsum.tendsto_sum_nat)
  have he := tendsto_nhds_unique h₁ (h₂.congr (fun n ↦ (hfin n).symm))
  dsimp [eta]
  linear_combination he

lemma zetaOne_ne_zero_real {x : ℝ} (hx : 0 < x) : riemannZeta₁ (x : ℂ) ≠ 0 := by
  let U := {z : ℂ | 0 < z.re}
  have hU : IsOpen U := isOpen_re_gt 0
  have hleft : AnalyticOnNhd ℂ (fun s : ℂ ↦ (s - 1) * eta s) U :=
    ((differentiable_id.sub_const 1).differentiableOn.mul eta_diff).analyticOnNhd hU
  have hright : AnalyticOnNhd ℂ (fun s : ℂ ↦ (1 - 2 * q 2 s) * riemannZeta₁ s) U := by
    have hq : Differentiable ℂ (q 2) := by unfold q; fun_prop
    exact ((((differentiable_const (c := (1 : ℂ))).sub (hq.const_mul 2)).mul
      differentiable_riemannZeta₁).differentiableOn).analyticOnNhd hU
  have he : EqOn (fun s : ℂ ↦ (s - 1) * eta s)
          (fun s : ℂ ↦ (1 - 2 * q 2 s) * riemannZeta₁ s) U := by
    refine hleft.eqOn_of_preconnected_of_eventuallyEq hright (convex_halfSpace_re_gt 0).isPreconnected
      (z₀ := (2 : ℂ)) (by simp [U]) ?_
    filter_upwards [(isOpen_re_gt 1).mem_nhds (show (2 : ℂ) ∈ {z | 1 < z.re} by simp)] with z hz
    have hz' : 1 < z.re := hz
    have h1 : z ≠ 1 := by intro h; rw [h, one_re] at hz'; exact lt_irrefl _ hz'
    rw [eta_zeta hz', riemannZeta_eq_inv_sub_mul h1]
    field_simp
  by_cases h : x = 1
  · simp [h, riemannZeta₁_one]
  intro heq
  have hxeq := he (show (x : ℂ) ∈ U from by simpa [U])
  change ((x : ℂ) - 1) * eta (x : ℂ) = (1 - 2 * q 2 (x : ℂ)) * riemannZeta₁ (x : ℂ) at hxeq
  rw [heq, mul_zero] at hxeq
  exact (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h)) (eta_pos hx).ne') hxeq

end OMA.X_oeis_a123066

namespace OMA.X_oeis_a123066

open Set Filter Finset MeasureTheory Complex
open scoped Topology ComplexOrder Interval

noncomputable def moment (B : ℕ → ℂ) (s : ℂ) : ℂ :=
  LSeries B (s + 1) + mellinErr B s

lemma kernel_integral_le (n : ℕ) {r : ℝ} (hr : 0 < r) {s : ℂ} (hs : r ≤ s.re) :
    ‖kernel n s‖ ≤ (kernel n (r : ℂ)).re := by
  let a := (n + 1 : ℝ)
  have ha : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz : s ≠ 0 := ne_zero_of_re_pos (hr.trans_le hs)
  rw [kernel_integral n hz, kernel_integral n (by exact_mod_cast hr.ne')]
  change ‖∫ t : ℝ in a..(a + 1), (t : ℂ) ^ (-(s+1))‖ ≤
    (∫ t : ℝ in a..(a + 1), (t : ℂ) ^ (-((r : ℂ)+1))).re
  have hh : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(r+1))) volume a (a+1) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    intro t ht
    exact (Real.continuousAt_rpow_const _ _ (.inl (by linarith [ht.1] : t ≠ 0))).continuousWithinAt
  have he : (∫ t : ℝ in a..(a+1), (t : ℂ) ^ (-((r : ℂ)+1))) =
      Complex.ofReal (∫ t : ℝ in a..(a+1), t ^ (-(r+1))) := by
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    change (t : ℂ) ^ (-((r : ℂ)+1)) = Complex.ofReal (t ^ (-(r+1)))
    rw [show (-((r : ℂ)+1)) = ((-(r+1) : ℝ) : ℂ) by push_cast; rfl]
    exact (Complex.ofReal_cpow (by linarith [ht.1] : 0 ≤ t) (-(r+1))).symm
  rw [he, Complex.ofReal_re]
  refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ hh
  refine Eventually.of_forall fun t ht ↦ ?_
  rw [cpow_norm (by linarith [ht.1]), neg_re, add_re, one_re]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1]) (by linarith)

lemma series_norm_shift (B : ℕ → ℂ) {s : ℂ} (hB : LSeriesSummable B (s+1)) :
    Summable (fun n : ℕ ↦ ‖B (n+1)‖ * (n + 1 : ℝ) ^ (-(s.re+1))) := by
  have hs : Summable (fun n : ℕ ↦ ‖LSeries.term B (s+1) n‖) :=
    summable_norm_iff.mpr hB
  apply (hs.comp_injective (i := fun n : ℕ ↦ n+1)
    (by intro n m h; exact Nat.add_right_cancel h)).congr
  intro n
  change ‖LSeries.term B (s+1) (n+1)‖ = _
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), div_eq_mul_inv, ← cpow_neg,
    norm_mul, ← Complex.ofReal_natCast, cpow_norm (by exact_mod_cast Nat.succ_pos n),
    neg_re, add_re, one_re, Nat.cast_succ]

lemma weighted_kernel_norm (B : ℕ → ℂ) {s : ℂ} (hs : 0 < s.re)
    (hB : LSeriesSummable B (s+1)) :
    Summable (fun n : ℕ ↦ ‖B (n+1) * kernel n s‖) := by
  exact (series_norm_shift B hB).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ by rw [norm_mul]; gcongr; exact kernel_norm_le n hs)

lemma moment_eq (B : ℕ → ℂ) {s : ℂ} (hs : 0 < s.re) (hB : LSeriesSummable B (s+1)) :
    moment B s = ∑' n : ℕ, B (n+1) * kernel n s := by
  have hs₁ : Summable (fun n : ℕ ↦ B (n+1) * (((n+1 : ℕ) : ℂ) ^ (-(s+1)))) := by
    apply (hB.comp_injective (i := fun n : ℕ ↦ n+1)
      (by intro n m h; exact Nat.add_right_cancel h)).congr
    intro n
    change LSeries.term B (s+1) (n+1) = _
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), div_eq_mul_inv, ← cpow_neg]
  have hs₂ := (weighted_kernel_norm B hs hB).of_norm
  have hb (n : ℕ) : LSeries.term B (s+1) (n+1) =
      B (n+1) * (((n+1 : ℕ) : ℂ) ^ (-(s+1))) := by
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), div_eq_mul_inv, ← cpow_neg]
  unfold moment LSeries mellinErr
  rw [hB.tsum_eq_zero_add, LSeries.term_zero, zero_add]
  simp_rw [hb, Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, mul_sub]
  rw [hs₂.tsum_sub (by simpa only [Nat.cast_add, Nat.cast_one] using hs₁)]
  ring

noncomputable def sums (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ range n, g (k+1)

lemma sums_bound (g : ℕ → ℂ) {C : ℝ} (hg : ∀ n, ‖g n‖ ≤ C) (n : ℕ) :
    ‖sums g n‖ ≤ C * n :=
  (norm_sum_le _ _).trans <| (sum_le_sum (fun i _ ↦ hg (i+1))).trans_eq (by simp [mul_comm])

lemma moment_identity (g : ℕ → ℂ) {C : ℝ} (hg : ∀ n, ‖g n‖ ≤ C)
    {s : ℂ} (hs : 1 < s.re) : s * moment (sums g) s = LSeries g s := by
  have hSg : LSeriesSummable g s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((LSeries.abscissaOfAbsConv_le_of_le_const ⟨C, fun n _ ↦ hg n⟩).trans_lt (by exact_mod_cast hs))
  have hS : LSeriesSummable (sums g) (s+1) := by
    refine LSeriesSummable_of_abscissaOfAbsConv_lt_re ((LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow
      (x := 1) ⟨C, fun n _ ↦ by simpa using sums_bound g hg n⟩).trans_lt ?_)
    have hlt : (2 : ℝ) < (s+1).re := by simp only [add_re, one_re]; linarith
    exact_mod_cast hlt
  rw [moment_eq _ (by linarith) hS, ← tsum_mul_left]
  have hz : s ≠ 0 := ne_zero_of_one_lt_re hs
  let Q (n : ℕ) : ℂ := ((n + 1 : ℕ) : ℂ) ^ (-s)
  have hstep (n : ℕ) : s * (sums g (n+1) * kernel n s) =
      sums g (n+1) * (Q n - Q (n+1)) := by
    unfold kernel Q
    push_cast
    field_simp
  have htel (N : ℕ) :
      (∑ n ∈ range N, s * (sums g (n+1) * kernel n s)) =
        (∑ n ∈ range N, g (n+1) * Q n) - sums g N * Q N := by
    induction N with
    | zero => simp [sums]
    | succ N ih =>
      rw [sum_range_succ, ih, sum_range_succ, hstep, show sums g (N+1) = sums g N + g (N+1) from
        sum_range_succ _ _]
      ring
  have hterm (n : ℕ) : g (n+1) * Q n = LSeries.term g s (n+1) := by
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), div_eq_mul_inv, ← cpow_neg]
  have hmainSum : HasSum (fun n : ℕ ↦ g (n+1) * Q n) (LSeries g s) := by
    simp_rw [hterm]
    have hshift := hSg.comp_injective (i := fun n : ℕ ↦ n+1)
      (by intro n m h; exact Nat.add_right_cancel h)
    have hval : LSeries g s = ∑' n : ℕ, LSeries.term g s (n + 1) := by
      change (∑' n, LSeries.term g s n) = _
      rw [hSg.tsum_eq_zero_add, LSeries.term_zero, zero_add]
    rw [hval]
    exact hshift.hasSum
  have htail : Tendsto (fun n : ℕ ↦ sums g n * Q n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ ↦ C * (n + 1 : ℝ) ^ (1 - s.re)) ?_ ?_
    · intro n
      change ‖sums g n * (((n+1 : ℕ) : ℂ) ^ (-s))‖ ≤ _
      rw [norm_mul, ← Complex.ofReal_natCast, cpow_norm (by exact_mod_cast Nat.succ_pos n), neg_re]
      rw [Nat.cast_succ]
      refine (mul_le_mul_of_nonneg_right (sums_bound g hg n) (by positivity)).trans ?_
      have h₁ : 0 ≤ C := (norm_nonneg _).trans (hg 1)
      calc
        _ ≤ C * (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-s.re) := by
          gcongr
          linarith
        _ = C * (n + 1 : ℝ) ^ (1 - s.re) := by
          rw [mul_assoc, show (1 - s.re) = 1 + -s.re by ring, Real.rpow_add (by positivity),
            Real.rpow_one]
    · have hz : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) ^ (1 - s.re)) atTop (𝓝 0) := by
        have hc : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
          tendsto_atTop_mono (fun n : ℕ ↦ show (n : ℝ) ≤ (n : ℝ) + 1 by linarith)
            tendsto_natCast_atTop_atTop
        have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp hc
        simpa [Function.comp_def, neg_sub] using h
      simpa using tendsto_const_nhds.mul hz
  have hSA := ((weighted_kernel_norm (sums g) (by linarith) hS).of_norm.mul_left s).hasSum
  have hlim := (hmainSum.tendsto_sum_nat.sub htail).congr (fun N ↦ (htel N).symm)
  exact tendsto_nhds_unique hSA.tendsto_sum_nat (by simpa using hlim)

lemma moment_dominate (B : ℕ → ℂ) (hB : 0 ≤ B) {s : ℂ} {r : ℝ}
    (hr : 0 < r) (hrs : r ≤ s.re) (hS : LSeriesSummable B (s+1))
    (hR : LSeriesSummable B ((r : ℂ)+1)) :
    ‖moment B s‖ ≤ (moment B (r : ℂ)).re := by
  have h := weighted_kernel_norm B (hr.trans_le hrs) hS
  have h' := weighted_kernel_norm B (s := (r : ℂ)) (by simpa) hR
  rw [moment_eq B (hr.trans_le hrs) hS, moment_eq B (by simpa) hR, Complex.re_tsum h'.of_norm]
  refine (norm_tsum_le_tsum_norm h).trans <| h.tsum_le_tsum (fun n ↦ ?_)
    (h'.of_norm.map Complex.reCLM Complex.reCLM.continuous)
  rw [norm_mul, ← Complex.re_eq_norm.mpr (hB _), mul_re]
  have him : (B (n+1)).im = 0 := (Complex.nonneg_iff.mp (hB _)).2.symm
  rw [him, zero_mul, sub_zero]
  exact mul_le_mul_of_nonneg_left (kernel_integral_le n hr hrs) (Complex.nonneg_iff.mp (hB _)).1

end OMA.X_oeis_a123066

namespace OMA.X_oeis_a123066

open Set Filter Finset MeasureTheory Complex
open scoped Topology ComplexOrder

noncomputable def continuation (B : ℕ → ℂ) (ε C : ℂ) (s : ℂ) : ℂ :=
  1 + ε * C - ε * s * moment B s

lemma continuation_diff (B : ℕ → ℂ) (ε C : ℂ) {K β : ℝ}
    (hK : 0 ≤ K) (hB : ∀ n, ‖B n‖ ≤ K * n) (hβ : 0 ≤ β)
    (hA : LSeries.abscissaOfAbsConv B ≤ (β + 1 : ℝ)) :
    DifferentiableOn ℂ (continuation B ε C) {s : ℂ | β < s.re} := by
  have hdL : DifferentiableOn ℂ (fun s : ℂ ↦ LSeries B (s+1)) {s : ℂ | β < s.re} := by
    apply (LSeries_differentiableOn B).comp (differentiable_id.add_const 1).differentiableOn
    intro s hs
    change LSeries.abscissaOfAbsConv B < (s+1).re
    rw [Complex.add_re, Complex.one_re]
    have hh : β + 1 < s.re + 1 := by have hb : β < s.re := hs; linarith
    exact hA.trans_lt (by exact_mod_cast hh)
  have hErr := (mellinErr_diff B hK hB).mono
    (show {s : ℂ | β < s.re} ⊆ {s : ℂ | 0 < s.re} from fun s hs ↦ hβ.trans_lt hs)
  have hm : DifferentiableOn ℂ (moment B) {s : ℂ | β < s.re} := hdL.add hErr
  have hc : DifferentiableOn ℂ (fun s : ℂ ↦ ε * s) {s : ℂ | β < s.re} := by fun_prop
  exact (differentiableOn_const (c := 1 + ε * C)).sub (hc.mul hm)

lemma zetaDenom_real_ne_zero (k : ℕ) (a : ℕ → ℕ) {x : ℝ} (hx : 0 < x) :
    zetaDenom k a (x : ℂ) ≠ 0 := by
  unfold zetaDenom
  apply prod_ne_zero_iff.mpr
  intro j hj
  apply pow_ne_zero
  have h : 0 < (j + 1 : ℝ) * x := by positivity
  simpa only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast]
    using zetaOne_ne_zero_real h

lemma factor_identity {f : ℂ → ℂ} (k : ℕ) (a : ℕ → ℕ) (P : Polynomial ℂ)
    (hP : (1 - 2 * Polynomial.X) - (1 - Polynomial.X) *
      (∏ j ∈ range k, (1 - Polynomial.X ^ (j + 1)) ^ a j) = Polynomial.X ^ (k+1) * P)
    {β : ℝ} (hf : DifferentiableOn ℂ f {s : ℂ | β < s.re})
    (he : ∀ s : ℂ, 1 < s.re → f s = LSeries chi s) :
    EqOn (fun s ↦ zetaDenom k a s * f s) (fun s ↦ zetaNumer k a s * auxProduct k a s)
      {s : ℂ | max β (1 / (k + 1 : ℝ)) < s.re} := by
  let t := 1 / (k + 1 : ℝ)
  let U := {s : ℂ | max β t < s.re}
  have hU : IsOpen U := isOpen_re_gt _
  have hleft : AnalyticOnNhd ℂ (fun s ↦ zetaDenom k a s * f s) U :=
    ((zetaDenom_diff k a).differentiableOn.mul (hf.mono fun z hz ↦
      ((le_max_left β t).trans_lt hz))).analyticOnNhd hU
  have hright : AnalyticOnNhd ℂ (fun s ↦ zetaNumer k a s * auxProduct k a s) U :=
    ((zetaNumer_diff k a).differentiableOn.mul ((auxProduct_diff k a P hP).mono fun z hz ↦
      ((le_max_right β t).trans_lt hz))).analyticOnNhd hU
  let c : ℝ := max 1 (max β t) + 1
  have hc : c > max β t := (le_max_right _ _).trans_lt (lt_add_one _)
  have hc₁ : 1 < c := (le_max_left _ _).trans_lt (lt_add_one _)
  refine hleft.eqOn_of_preconnected_of_eventuallyEq hright (convex_halfSpace_re_gt _).isPreconnected
    (z₀ := (c : ℂ)) (by simpa [U] using hc) ?_
  filter_upwards [(isOpen_re_gt 1).mem_nhds (show (c : ℂ) ∈ {s | 1 < s.re} by simpa)]
    with z hz
  rw [he z hz]
  exact zetaDenom_identity k a hz

lemma abscissa_le_one_of_sign (B : ℕ → ℂ) (ε C : ℂ) {K : ℝ}
    (hε : ε ≠ 0) (hB₀ : 0 ≤ B) (hK : 0 ≤ K) (hB : ∀ n, ‖B n‖ ≤ K * n)
    (hinit : ∀ s : ℂ, 1 < s.re → continuation B ε C s = LSeries chi s) :
    LSeries.abscissaOfAbsConv B ≤ 1 := by
  by_contra! hbig
  have hAbd : LSeries.abscissaOfAbsConv B ≤ ((1 : ℝ) : EReal) + 1 :=
    LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow
      (x := 1) ⟨K, fun n _ ↦ by simpa using hB n⟩
  have hnt : LSeries.abscissaOfAbsConv B ≠ ⊤ := ne_top_of_le_ne_top (EReal.add_ne_top (EReal.coe_ne_top _) (EReal.coe_ne_top 1)) hAbd
  have hnb : LSeries.abscissaOfAbsConv B ≠ ⊥ := by
    intro h
    rw [h] at hbig
    exact (not_lt_of_ge bot_le) hbig
  let x := (LSeries.abscissaOfAbsConv B).toReal
  have hx : LSeries.abscissaOfAbsConv B = (x : EReal) := (EReal.coe_toReal hnt hnb).symm
  have hx₁ : 1 < x := by
    rw [hx] at hbig
    exact_mod_cast hbig
  let β : ℝ := x - 1
  have hβ : 0 < β := by dsimp [β]; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (β⁻¹)
  have hkt : 1 / (k + 1 : ℝ) < β := by
    rw [one_div, inv_lt_comm₀ (by positivity) hβ]
    exact hk.trans (lt_add_one _)
  obtain ⟨a, P, hP⟩ := factorPoly k
  let f := continuation B ε C
  have hβA : LSeries.abscissaOfAbsConv B ≤ (β + 1 : ℝ) := by rw [show β+1 = x by dsimp [β]; ring, ← hx]
  have hf := continuation_diff B ε C hK hB hβ.le hβA
  have hfac := factor_identity k a P hP hf hinit
  rw [max_eq_left hkt.le] at hfac
  let g (z : ℂ) : ℂ := (1 + ε*C - (zetaNumer k a (z - 1) * auxProduct k a (z - 1)) /
    zetaDenom k a (z - 1)) / (ε * (z - 1)) - mellinErr B (z - 1)
  let V := {z : ℂ | 1 / (k + 1 : ℝ) < (z - 1).re} ∩ {z : ℂ | zetaDenom k a (z - 1) ≠ 0}
  have hV : IsOpen V := by
    have hcont : Continuous (fun z : ℂ ↦ z - 1) := by fun_prop
    refine ((continuous_re.comp hcont).isOpen_preimage _ isOpen_Ioi).inter ?_
    exact ((zetaDenom_diff k a).continuous.comp hcont).isOpen_preimage _ isOpen_compl_singleton
  have hxV : (x : ℂ) ∈ V := by
    refine ⟨?_, ?_⟩
    · change 1 / (k + 1 : ℝ) < ((x : ℂ) - 1).re
      simpa only [Complex.sub_re, Complex.ofReal_re, Complex.one_re] using hkt
    · change zetaDenom k a ((x : ℂ) - 1) ≠ 0
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact zetaDenom_real_ne_zero k a hβ
  have hg : DifferentiableOn ℂ g V := by
    have hid : Differentiable ℂ (fun z : ℂ ↦ z - 1) := differentiable_id.sub_const 1
    have hnum := ((zetaNumer_diff k a).comp hid).differentiableOn (s := V)
    have hden := ((zetaDenom_diff k a).comp hid).differentiableOn (s := V)
    have hprod := (auxProduct_diff k a P hP).comp hid.differentiableOn (show MapsTo _ V _ from
      fun _ hz ↦ hz.1)
    have herr := (mellinErr_diff B hK hB).comp hid.differentiableOn (show MapsTo _ V _ from
      fun _ hz ↦ (by positivity : 0 < 1 / (k + 1 : ℝ)).trans hz.1)
    exact (((differentiableOn_const (c := 1 + ε*C)).sub ((hnum.mul hprod).div hden fun _ hz ↦ hz.2)).div
      (hid.differentiableOn.const_mul ε) (fun z hz ↦ mul_ne_zero hε
        (ne_zero_of_re_pos ((by positivity : 0 < 1 / (k + 1 : ℝ)).trans hz.1)))).sub herr
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV (x : ℂ) hxV
  apply landauLocal B hB₀ hx hr g (hg.mono hball)
  intro z hz hzr
  have hzV := hball hz
  have hzβ : β < (z - 1).re := by simp [β, Complex.sub_re, hzr]
  have hh := hfac hzβ
  have hh' : continuation B ε C (z - 1) =
      (zetaNumer k a (z - 1) * auxProduct k a (z - 1)) / zetaDenom k a (z - 1) :=
    (eq_div_iff hzV.2).mpr ((mul_comm _ _).trans hh)
  have hzn : z - 1 ≠ 0 := ne_zero_of_re_pos (hβ.trans hzβ)
  dsimp only [g]
  rw [← hh', continuation, moment]
  field_simp [hε, hzn] <;> ring_nf

noncomputable def primeRoot (p : ℕ) : ℝ := Real.log 2 / Real.log p

lemma primeRoot_pos {p : ℕ} (hp : p.Prime) : 0 < primeRoot p :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by exact_mod_cast hp.one_lt))

lemma primeRoot_le_one {p : ℕ} (hp : p.Prime) : primeRoot p ≤ 1 := by
  apply (div_le_one (Real.log_pos (by exact_mod_cast hp.one_lt))).2
  exact Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)

lemma q_primeRoot {p : ℕ} (hp : p.Prime) : q p (primeRoot p : ℂ) = 1 / 2 := by
  unfold q primeRoot
  rw [← ofReal_neg, ← ofReal_mul, ← Complex.ofReal_exp]
  have hlog : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  rw [show -Real.log p * (Real.log 2 / Real.log p) = -Real.log 2 by field_simp]
  rw [Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

lemma continuation_primeRoot {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {s : ℂ | 0 < s.re})
    (he : ∀ s : ℂ, 1 < s.re → f s = LSeries chi s) {p : ℕ} (hp : p.Prime) :
    f (primeRoot p : ℂ) = 0 := by
  have hr := primeRoot_pos hp
  obtain ⟨k, hk⟩ := exists_nat_gt (primeRoot p)⁻¹
  have hkt : 1 / (k + 1 : ℝ) < primeRoot p := by
    rw [one_div, inv_lt_comm₀ (by positivity) hr]
    exact hk.trans (lt_add_one _)
  obtain ⟨a, P, hP⟩ := factorPoly k
  have heq := factor_identity k a P hP hf he
  have hz : (primeRoot p : ℂ) ∈ {s | max 0 (1 / (k + 1 : ℝ)) < s.re} := by
    change max 0 (1 / (k + 1 : ℝ)) < (primeRoot p : ℂ).re
    rw [Complex.ofReal_re]
    exact max_lt_iff.mpr ⟨hr, hkt⟩
  have hval := heq hz
  dsimp only at hval
  rw [auxProduct_zero k a (⟨p, hp⟩ : Nat.Primes) (q_primeRoot hp), mul_zero] at hval
  exact (mul_eq_zero.mp hval).resolve_left (zetaDenom_real_ne_zero k a hr)

end OMA.X_oeis_a123066

namespace OMA.X_oeis_a123066

open Set Filter Finset Complex
open scoped Topology ComplexOrder

lemma primeRoot_injective : Set.InjOn primeRoot {p : ℕ | p.Prime} := by
  intro p hp q hq he
  have hp' : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hq' : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hlog : Real.log (p : ℝ) = Real.log q := by
    unfold primeRoot at he
    exact (mul_left_cancel₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
      ((div_eq_div_iff hp'.ne' hq'.ne').mp he)).symm
  exact_mod_cast Real.strictMonoOn_log.injOn (show (p : ℝ) ∈ Set.Ioi (0 : ℝ) by exact Set.mem_Ioi.mpr (by exact_mod_cast hp.pos))
    (show (q : ℝ) ∈ Set.Ioi (0 : ℝ) by exact Set.mem_Ioi.mpr (by exact_mod_cast hq.pos)) hlog

lemma count_prime_roots {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f {s : ℂ | 0 < s.re})
    (hroot : ∀ p : ℕ, p.Prime → f (primeRoot p : ℂ) = 0)
    {c : ℝ} (hc : 2 ≤ c) (hfc : f (c : ℂ) ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) {M : ℝ} (hM : 1 ≤ M)
    (hbound : ∀ z ∈ Metric.sphere (c : ℂ) (c - 1 / (2 * (m : ℝ))), ‖f z‖ ≤ M) :
    (Nat.primeCounting (2^m) : ℝ) ≤
      Real.log (M / ‖f (c : ℂ)‖) / Real.log ((c - 1 / (2 * (m : ℝ))) / (c - 1 / (m : ℝ))) := by
  let r : ℝ := c - 1 / (m : ℝ)
  let R : ℝ := c - 1 / (2 * (m : ℝ))
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm₀ : 0 < (m : ℝ) := by linarith
  have hr : 0 < r := by
    have hh : 1 / (m : ℝ) ≤ 1 := (div_le_one hm₀).2 hm₁
    dsimp [r]; linarith
  have hRr : r < R := by
    dsimp [r, R]
    have he : 1 / (2 * (m : ℝ)) = (1 / (m : ℝ)) / 2 := by ring
    rw [he]
    have hp : 0 < 1 / (m : ℝ) := by positivity
    linarith
  have hR : 0 < R := hr.trans hRr
  have hRp : Metric.closedBall (c : ℂ) R ⊆ {s : ℂ | 0 < s.re} := by
    intro z hz
    change 0 < z.re
    have hz' : ‖(c : ℂ) - z‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm'] using hz
    have hh := (abs_re_le_norm ((c : ℂ) - z)).trans hz'
    rw [sub_re, ofReal_re] at hh
    have hd : 0 < 1 / (2 * (m : ℝ)) := by positivity
    linarith [le_abs_self (c - z.re)]
  have hrp := (Metric.closedBall_subset_closedBall hRr.le).trans hRp
  have hJ := (hf.mono (by simpa [abs_of_pos hR] using hRp)).sum_divisor_le
    (r := r) (R := R) (M := M) (by simpa [abs_of_pos hr]) (by simpa [abs_of_pos hR, abs_of_pos hr])
    hM hfc (by rw [abs_of_pos hR]; exact hbound)
  rw [abs_of_pos hr] at hJ
  let S := Nat.primesLE (2^m)
  let Z : Finset ℂ := S.image fun p ↦ (primeRoot p : ℂ)
  have hcard : Z.card = Nat.primeCounting (2^m) := by
    unfold Z
    rw [Finset.card_image_of_injOn, Nat.primesLE_card_eq_primeCounting]
    intro p hp q hq he
    exact primeRoot_injective (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq)
      (Complex.ofReal_injective he)
  have hZ (p : ℕ) (hp : p ∈ S) : (primeRoot p : ℂ) ∈ Metric.closedBall (c : ℂ) r := by
    have hpr := Nat.prime_of_mem_primesLE hp
    have hlog : Real.log p ≤ (m : ℝ) * Real.log 2 := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast Nat.le_of_mem_primesLE hp)
    have hrp₁ : 1 / (m : ℝ) ≤ primeRoot p := by
      rw [primeRoot, le_div_iff₀ (Real.log_pos (by exact_mod_cast hpr.one_lt))]
      calc
        _ ≤ (1 / (m : ℝ)) * ((m : ℝ) * Real.log 2) := by gcongr
        _ = _ := by field_simp
    have hpc : primeRoot p ≤ c := (primeRoot_le_one hpr).trans (by linarith)
    rw [Metric.mem_closedBall, Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hpc)]
    dsimp [r]; linarith
  let D := MeromorphicOn.divisor f (Metric.closedBall (c : ℂ) r)
  have hDn : 0 ≤ D := MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hf.mono hrp)
  have hDpos (z : ℂ) (hz : z ∈ Z) : 1 ≤ D z := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    have hzball := hZ p hp
    have hzpos := hrp hzball
    have hzero := hroot p (Nat.prime_of_mem_primesLE hp)
    let z := (primeRoot p : ℂ)
    have hn : analyticOrderAt f z ≠ ⊤ := by
      intro he
      have hzero' := analyticOrderAt_eq_top.mp he
      have hall : EqOn f 0 {s : ℂ | 0 < s.re} :=
        hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
          (convex_halfSpace_re_gt 0).isPreconnected hzpos hzero'
      exact hfc (hall (show (c : ℂ) ∈ {s : ℂ | 0 < s.re} by simp; linarith))
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hn
    have hpos : 0 < d := by
      by_contra! h
      have dz : d = 0 := by omega
      exact (hf z hzpos).analyticOrderAt_eq_zero.mp (by simpa [dz] using hd.symm) hzero
    change 1 ≤ MeromorphicOn.divisor f (Metric.closedBall (c : ℂ) r) z
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (hf.mono hrp) hzball, ← hd]
    simpa
  have hsup := D.finiteSupport (isCompact_closedBall ..)
  have hfin : (Nat.primeCounting (2^m) : ℤ) ≤ ∑ᶠ z, D z := by
    rw [← hcard]
    calc
      _ = ∑ z ∈ Z, (1 : ℤ) := by simp
      _ ≤ ∑ z ∈ Z, D z := sum_le_sum hDpos
      _ ≤ ∑ᶠ z, D z := by
        rw [finsum_eq_sum _ hsup]
        calc
          _ ≤ ∑ z ∈ Z ∪ hsup.toFinset, D z := sum_le_sum_of_subset_of_nonneg
            (subset_union_left) (fun z _ _ ↦ hDn z)
          _ = _ := by
            symm
            apply sum_subset subset_union_right
            intro z _ hz
            have hh : z ∉ Function.support D := by simpa using hz
            simpa [Function.mem_support] using hh
  exact (by exact_mod_cast hfin : (Nat.primeCounting (2^m) : ℝ) ≤ ↑(∑ᶠ z, D z)).trans hJ


lemma primeCounting_pow_two_ge {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) ^ m ≤ (Nat.primeCounting (2^m) : ℝ) * m + (m : ℝ) + 1 := by
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast hm
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : Real.log ((2 : ℝ)^m) = (m : ℝ) * Real.log 2 := Real.log_pow _ _
  have hl' : Real.log ((2 : ℝ)^m + 1) ≤ ((m : ℝ) + 1) * Real.log 2 := by
    rw [← Nat.cast_succ, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [pow_succ]
    nlinarith [one_le_pow₀ (n := m) (by norm_num : (1 : ℝ) ≤ 2)]
  have h := Chebyshev.pi_ge (2^m)
  push_cast at h
  rw [hl, div_le_iff₀ (mul_pos hm₀ hlog2)] at h
  by_contra! hh
  have hp := mul_lt_mul_of_pos_right hh hlog2
  nlinarith

lemma signed_growth_impossible {B : ℕ → ℂ} {ε C : ℂ} {K : ℝ}
    (hε : ‖ε‖ = 1) (hB₀ : 0 ≤ B) (hK : 0 ≤ K) (hB : ∀ n, ‖B n‖ ≤ K * n)
    (hinit : ∀ s : ℂ, 1 < s.re → continuation B ε C s = LSeries chi s) : False := by
  let f := continuation B ε C
  have hε₀ : ε ≠ 0 := by intro h; simp [h] at hε
  have hA := abscissa_le_one_of_sign B ε C hε₀ hB₀ hK hB hinit
  have hf := continuation_diff B ε C (β := 0) hK hB (by simp) (by simpa using hA)
  have hfa := hf.analyticOnNhd (isOpen_re_gt 0)
  have hroot (p : ℕ) (hp : p.Prime) : f (primeRoot p : ℂ) = 0 :=
    continuation_primeRoot hf hinit hp
  have hsum {s : ℂ} (hs : 0 < s.re) : LSeriesSummable B (s+1) := by
    have hs' : (1 : ℝ) < (s+1).re := by simp only [add_re, one_re]; linarith
    exact LSeriesSummable_of_abscissaOfAbsConv_lt_re (hA.trans_lt (by exact_mod_cast hs'))
  have hlim : Tendsto (fun c : ℝ ↦ LSeries chi (c : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    rw [← chi_one]
    apply LSeries.tendsto_atTop
    have h : LSeries.abscissaOfAbsConv chi ≤ (1 : EReal) :=
      LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ ↦ chi_norm_le n⟩
    exact h.trans_lt (EReal.coe_lt_top 1)
  obtain ⟨c, hc, hcn⟩ := ((eventually_ge_atTop (2 : ℝ)).and
    (hlim.eventually_ne (by norm_num : (1 : ℂ) ≠ 0))).exists
  have hfc : f (c : ℂ) ≠ 0 := by
    change continuation B ε C (c : ℂ) ≠ 0
    rw [hinit (c : ℂ) (by simpa using (by linarith : 1 < c))]
    exact hcn
  let M : ℝ := (1+‖C‖) * (1+6*c)
  have hM : 1 ≤ M := by dsimp [M]; nlinarith [norm_nonneg C]
  have hcount (m : ℕ) (hm : 1 ≤ m) : (Nat.primeCounting (2^m) : ℝ) ≤
      (2*c*M/‖f (c : ℂ)‖) * (m : ℝ)^2 := by
    have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have hm₀ : 0 < (m : ℝ) := by linarith
    let δ : ℝ := 1 / (2*(m : ℝ))
    let r : ℝ := c - 1 / (m : ℝ)
    let R : ℝ := c - δ
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hR : 0 < R := by
      have hδ₁ : δ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      dsimp [R]; linarith
    have hr : 0 < r := by
      have hh : 1 / (m : ℝ) ≤ 1 := (div_le_one hm₀).2 hm₁
      dsimp [r]; linarith
    obtain ⟨p, hp, hpl, hpu⟩ := Nat.exists_prime_lt_and_le_two_mul (n := 2^(2*m)) (by positivity)
    let x := primeRoot p
    have hx : 0 < x := primeRoot_pos hp
    have hxδ : x ≤ δ := by
      have hl : (2 * (m : ℝ)) * Real.log 2 ≤ Real.log p := by
        have hh : Real.log ((2 : ℝ) ^ (2 * m)) ≤ Real.log p :=
          Real.log_le_log (by positivity) (by exact_mod_cast hpl.le)
        simpa [Real.log_pow] using hh
      dsimp [x, δ, primeRoot]
      rw [div_le_div_iff₀ (Real.log_pos (by exact_mod_cast hp.one_lt)) (by positivity), one_mul]
      linarith [mul_comm (Real.log 2) (2 * (m : ℝ))]
    have hx₁ : x⁻¹ ≤ 3 * (m : ℝ) := by
      have hl : Real.log p ≤ (2 * (m : ℝ) + 1) * Real.log 2 := by
        have hh : Real.log p ≤ Real.log ((2 : ℝ) ^ (2 * m + 1)) := by
          refine Real.log_le_log (by exact_mod_cast hp.pos) ?_
          rw [pow_succ]
          exact_mod_cast (show p ≤ 2^(2*m)*2 by omega)
        simpa [Real.log_pow] using hh
      dsimp [x, primeRoot]
      rw [inv_div, div_le_iff₀ (Real.log_pos (by norm_num))]
      nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) - 1 by linarith)
        (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le]
    have hval : ε * (x : ℂ) * moment B (x : ℂ) = 1 + ε*C := by
      have h := hroot p hp
      change 1 + ε*C - ε * (x : ℂ) * moment B (x : ℂ) = 0 at h
      exact (sub_eq_zero.mp h).symm
    have hmx : ‖moment B (x : ℂ)‖ ≤ (1 + ‖C‖) * (3 * (m : ℝ)) := by
      have hb := congrArg norm hval
      simp only [norm_mul, hε, one_mul, norm_real, Real.norm_of_nonneg hx.le] at hb
      have ht : x * ‖moment B (x : ℂ)‖ ≤ 1 + ‖C‖ := hb.le.trans <| by
        simpa [norm_mul, hε] using norm_add_le (1 : ℂ) (ε*C)
      calc
        _ ≤ (1 + ‖C‖) / x := by
          rw [le_div_iff₀ hx, mul_comm]
          exact ht
        _ ≤ _ := by rw [div_eq_mul_inv]; gcongr
    have hbz (z : ℂ) (hz : z ∈ Metric.sphere (c : ℂ) R) : ‖f z‖ ≤ M * m := by
      have hz' : ‖z - (c : ℂ)‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      have hrz : δ ≤ z.re := by
        have he := (abs_re_le_norm (z - (c : ℂ))).trans_eq hz'
        rw [sub_re, ofReal_re] at he
        dsimp [R] at he
        linarith [neg_le_abs (z.re - c)]
      have hz₀ : 0 < z.re := hδ.trans_le hrz
      have hnz : ‖z‖ ≤ 2*c := by
        have he := norm_add_le (z - (c : ℂ)) (c : ℂ)
        rw [sub_add_cancel, hz', norm_real, Real.norm_of_nonneg (by linarith)] at he
        dsimp [R] at he
        linarith
      have hmoment := (moment_dominate B hB₀ hx (hxδ.trans hrz) (hsum hz₀)
        (hsum (s := (x : ℂ)) (by simpa))).trans ((re_le_norm _).trans hmx)
      have hu : ‖1 + ε*C‖ ≤ 1+‖C‖ := by simpa [norm_mul, hε] using norm_add_le (1 : ℂ) (ε*C)
      calc
        ‖f z‖ ≤ ‖1 + ε*C‖ + ‖ε * z * moment B z‖ := norm_sub_le _ _
        _ = ‖1 + ε*C‖ + ‖z‖ * ‖moment B z‖ := by simp only [norm_mul, hε, one_mul]
        _ ≤ (1+‖C‖) + (2*c)*((1+‖C‖)*(3*(m : ℝ))) := by gcongr
        _ ≤ M * m := by
          have hterm := mul_le_mul_of_nonneg_right hm₁ (show 0 ≤ 1 + ‖C‖ by positivity)
          unfold M
          nlinarith
    have hJ := count_prime_roots hfa hroot hc hfc hm (M := M * m)
      (by nlinarith) hbz
    have hlog : δ / c ≤ Real.log (R / r) := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hR hr)
      rw [inv_div, show 1 - r / R = (R - r) / R by field_simp,
        show R - r = δ by dsimp [R, r, δ]; ring] at h
      refine (div_le_div_of_nonneg_left hδ.le hR ?_).trans h
      dsimp [R]; linarith
    have hlog₀ : 0 < Real.log (R / r) := (div_pos hδ (by linarith)).trans_le hlog
    have hnorm : 0 < ‖f (c : ℂ)‖ := norm_pos_iff.mpr hfc
    have hb := (Real.log_le_sub_one_of_pos (div_pos (by positivity) hnorm :
      0 < M * (m : ℝ) / ‖f (c : ℂ)‖)).trans (sub_le_self _ zero_le_one)
    change (Nat.primeCounting (2^m) : ℝ) ≤ Real.log (M * m / ‖f (c : ℂ)‖) /
      Real.log (R / r) at hJ
    refine hJ.trans ((div_le_div_of_nonneg_right hb hlog₀.le).trans ?_)
    refine (div_le_div_of_nonneg_left (by positivity) (div_pos hδ (by linarith)) hlog).trans_eq ?_
    dsimp [δ]
    field_simp
  let J : ℝ := 2*c*M/‖f (c : ℂ)‖
  have hup (m : ℕ) (hm : 1 ≤ m) : (2 : ℝ)^m ≤ J * (m : ℝ)^3 + m + 1 := by
    refine (primeCounting_pow_two_ge hm).trans ?_
    have h := mul_le_mul_of_nonneg_right (hcount m hm) (Nat.cast_nonneg (α := ℝ) m)
    dsimp [J]
    nlinarith
  have hlimit :
      Tendsto (fun m : ℕ ↦ (J * (m : ℝ)^3 + m + 1) / (2 : ℝ)^m) atTop (𝓝 0) := by
    have h₃ := tendsto_pow_const_div_const_pow_of_one_lt 3 (r := (2 : ℝ)) (by norm_num)
    have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 (r := (2 : ℝ)) (by norm_num)
    have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 (r := (2 : ℝ)) (by norm_num)
    simpa [add_div, mul_div_assoc] using ((tendsto_const_nhds.mul h₃).add h₁).add h₀
  have hcontra : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlimit
    (eventually_ge_atTop (1 : ℕ) |>.mono fun m hm ↦ (one_le_div (by positivity)).2 (hup m hm))
  norm_num at hcontra

end OMA.X_oeis_a123066


namespace OMA.X_oeis_a123066

open Set Filter Finset Complex
open scoped Topology ComplexOrder

lemma a_norm_le (n : ℕ) : |OMA.S_oeis_a123066.a n| ≤ n := by
  unfold OMA.S_oeis_a123066.a
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm (k : ℕ) : |(if Odd k.primeFactors.card then (1 : ℤ) else -1)| = 1 := by
    split <;> norm_num
  simp_rw [hterm, sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
  exact_mod_cast (show n+1-2 ≤ n by omega)

lemma chi_eq_bit {n : ℕ} (hn : n ≠ 0) :
    chi n = -((if Odd n.primeFactors.card then (1 : ℤ) else -1) : ℂ) := by
  by_cases h : Odd n.primeFactors.card
  · simp [chi, hn, h, h.neg_one_pow]
  · have he := Nat.not_odd_iff_even.mp h
    simp [chi, hn, h, he.neg_one_pow]

lemma no_eventual_sign (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (N : ℕ)
    (hN : ∀ n ≥ N, 0 ≤ ε * (OMA.S_oeis_a123066.a n : ℝ)) : False := by
  have hεn : ‖(ε : ℂ)‖ = 1 := by rcases hε with h|h <;> simp [h]
  let C : ℂ := (N : ℂ)
  let g : ℕ → ℂ := (C + (ε : ℂ)) • LSeries.delta - (ε : ℂ) • chi
  have hg₁ : g 1 = C := by simp [g, LSeries.delta, chi_one]
  have hg (n : ℕ) (hn : 1 < n) :
      g n = (ε : ℂ) * (((if Odd n.primeFactors.card then (1 : ℤ) else -1) : ℤ) : ℂ) := by
    simp only [g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, LSeries.delta, if_neg hn.ne',
      mul_zero, chi_eq_bit (by omega : n ≠ 0), mul_neg, zero_sub, neg_neg]
    split <;> simp
  have hS (n : ℕ) (hn : 1 ≤ n) :
      sums g n = C + (ε : ℂ) * (OMA.S_oeis_a123066.a n : ℂ) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn₀ : n = 0
      · subst n
        simp [sums, hg₁, OMA.S_oeis_a123066.a]
      have hna : 1 ≤ n := Nat.pos_of_ne_zero hn₀
      rw [sums, sum_range_succ, show (∑ x ∈ range n, g (x+1)) = sums g n from rfl, ih hna,
        hg _ (by omega)]
      have ha : OMA.S_oeis_a123066.a (n+1) = OMA.S_oeis_a123066.a n +
          (if Odd (n+1).primeFactors.card then 1 else -1) := by
        unfold OMA.S_oeis_a123066.a
        rw [sum_Icc_succ_top (by omega : 2 ≤ n+1)]
      rw [ha, Int.cast_add]
      ring
  have hB : 0 ≤ sums g := by
    intro n
    by_cases hn : n = 0
    · simp [hn, sums]
    rw [hS n (by omega)]
    change 0 ≤ (N : ℂ) + (ε : ℂ) * (OMA.S_oeis_a123066.a n : ℂ)
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    apply Complex.zero_le_real.mpr
    by_cases h : N ≤ n
    · exact add_nonneg (by positivity) (hN n h)
    · have hnorm : |(OMA.S_oeis_a123066.a n : ℝ)| ≤ (n : ℝ) := by exact_mod_cast a_norm_le n
      have hnN : (n : ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
      rcases hε with hε'|hε' <;> rw [hε'] <;>
        linarith [le_abs_self (OMA.S_oeis_a123066.a n : ℝ),
          neg_le_abs (OMA.S_oeis_a123066.a n : ℝ)]
  have hK (n : ℕ) : ‖g n‖ ≤ (N : ℝ) + 2 := by
    have hd : ‖(LSeries.delta : ℕ → ℂ) n‖ ≤ 1 := by by_cases h : n = 1 <;> simp [LSeries.delta, h]
    have hC : ‖C‖ = N := by simp [C]
    change ‖(C + (ε : ℂ)) * LSeries.delta n - (ε : ℂ) * chi n‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, hεn, one_mul]
    calc
      _ ≤ (‖C‖ + ‖(ε : ℂ)‖) * 1 + 1 := by
        gcongr
        · exact norm_add_le _ _
        · exact chi_norm_le _
      _ = _ := by rw [hC, hεn]; ring
  apply signed_growth_impossible (B := sums g) (K := (N : ℝ) + 2) (C := C) hεn hB
    (by positivity) (sums_bound g hK)
  intro s hs
  have hχ : LSeriesSummable chi s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ ↦ chi_norm_le n⟩).trans_lt
        (by exact_mod_cast hs))
  have hdelta : LSeriesSummable LSeries.delta s := by
    exact (hasSum_ite_eq (1 : ℕ) (1 : ℂ)).summable.congr fun n ↦ (LSeries.term_delta s n).symm
  have heq : LSeries g s = C + (ε : ℂ) - (ε : ℂ) * LSeries chi s := by
    change LSeries ((C + (ε : ℂ)) • LSeries.delta - (ε : ℂ) • chi) s = _
    rw [LSeries_sub (hdelta.smul _) (hχ.smul _), LSeries_smul, LSeries_smul, LSeries_delta]
    simp
  have hn := moment_identity g hK hs
  unfold continuation
  rw [mul_assoc, hn, heq]
  rcases hε with h | h <;> simp [h] <;> ring

end OMA.X_oeis_a123066

theorem oma_root_main_oeis_a123066 : type_of% @OMA.S_oeis_a123066.main := by
  open OMA.X_oeis_a123066 in
  constructor
  · intro N
    by_contra! h
    exact no_eventual_sign 1 (Or.inl rfl) N fun n hn ↦ by
      simpa only [one_mul] using (show (0 : ℝ) ≤ (OMA.S_oeis_a123066.a n : ℝ) by exact_mod_cast h n hn)
  · intro N
    by_contra! h
    exact no_eventual_sign (-1) (Or.inr rfl) N fun n hn ↦ by
      simpa only [neg_one_mul, neg_nonneg] using
        (show (OMA.S_oeis_a123066.a n : ℝ) ≤ 0 by exact_mod_cast h n hn)

-- Tail (Claude Code): H2 (infinitely many positive terms) is the root's second conjunct.
theorem OMA.solution : OMA.R_oeis_a123066_R1.H2 := by
  intro N
  obtain ⟨n, hn, h⟩ := oma_root_main_oeis_a123066.2 N
  exact ⟨n, hn, h⟩
