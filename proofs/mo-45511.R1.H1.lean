import OMAReductions.R_mo_45511_R1

/-!
# Proof of H1 for MathOverflow 45511 (Coercive higher-degree polynomials)

Credit: @bigdegenenergy

We prove `OMA.R_mo_45511_R1.H1`: if `f ∈ ℚ[x, y]` maps `ℤ × ℤ` into `ℕ`, has total degree
`d ≥ 4`, and its leading homogeneous component `f_d` is strictly positive on `ℝ² \ {(0, 0)}`,
then `valueCount f n = O(n / sqrt (log n))`.

By compactness of the unit sphere `S = { p : ℝ × ℝ | ‖p‖ = 1 }`, `f_d` attains a strictly
positive minimum `c > 0` on `S`, while the sum of absolute values of lower-degree homogeneous
components is bounded above by some `B ≥ 0` on `S`. By homogeneity, for all `(x, y) ∈ ℝ²`
with `‖(x, y)‖ ≥ max 1 (2 * B / c)`, we have `f(x, y) ≥ (c / 2) * ‖(x, y)‖^4`.
Hence every integer pair `(x, y)` with `f(x, y) ≤ n` lies in a square box of side
`O(n^(1/4))`, which contains `O(n^(1/2))` lattice points. Therefore
`valueCount f n = O(n^(1/2)) = O(n / sqrt (log n))`.
-/

namespace OMA.P_mo_45511_R1_H1

open Filter Asymptotics

private lemma exists_coercive_quartic_bound (f : MvPolynomial (Fin 2) ℚ)
    (hd4 : 4 ≤ f.totalDegree)
    (hpos : ∀ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) →
      0 < MvPolynomial.aeval ![u, v] (MvPolynomial.homogeneousComponent f.totalDegree f)) :
    ∃ c R : ℝ, 0 < c ∧ 1 ≤ R ∧
      ∀ p : ℝ × ℝ, R ≤ ‖p‖ →
        c * ‖p‖ ^ 4 ≤ MvPolynomial.aeval ![p.1, p.2] f := by
  set d := f.totalDegree
  set S : Set (ℝ × ℝ) := Metric.sphere (0 : ℝ × ℝ) 1
  have hS_compact : IsCompact S := isCompact_sphere (0 : ℝ × ℝ) 1
  have hS_nonempty : S.Nonempty := by
    refine ⟨((1 : ℝ), (0 : ℝ)), ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, Prod.norm_def]
    simp
  have hPd_cont : Continuous (fun p : ℝ × ℝ =>
      MvPolynomial.aeval ![p.1, p.2] (MvPolynomial.homogeneousComponent d f)) :=
    OMA.R_mo_45511_R1.continuous_aeval_pair _
  obtain ⟨p₀, hp₀S, hp₀_min⟩ := hS_compact.exists_isMinOn hS_nonempty hPd_cont.continuousOn
  set c₀ : ℝ := MvPolynomial.aeval ![p₀.1, p₀.2] (MvPolynomial.homogeneousComponent d f)
  have hc₀_pos : 0 < c₀ := by
    have hp₀_norm : ‖p₀‖ = 1 := by
      simpa [S, Metric.mem_sphere, dist_zero_right] using hp₀S
    have hp₀_ne : p₀.1 ≠ 0 ∨ p₀.2 ≠ 0 := by
      by_contra h
      push Not at h
      rw [Prod.norm_def, h.1, h.2] at hp₀_norm
      norm_num at hp₀_norm
    exact hpos p₀.1 p₀.2 hp₀_ne
  set Q : ℝ × ℝ → ℝ := fun p =>
    ∑ i ∈ Finset.range d,
      |MvPolynomial.aeval ![p.1, p.2] (MvPolynomial.homogeneousComponent i f)|
  have hQ_cont : Continuous Q := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact (OMA.R_mo_45511_R1.continuous_aeval_pair _).abs
  obtain ⟨p₁, hp₁S, hp₁_max⟩ := hS_compact.exists_isMaxOn hS_nonempty hQ_cont.continuousOn
  set B : ℝ := Q p₁
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨c₀ / 2, max 1 (2 * B / c₀), half_pos hc₀_pos, le_max_left _ _, ?_⟩
  intro p hp
  set r : ℝ := ‖p‖
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hp
  have hr_pos : 0 < r := by linarith
  have hr_ge : 2 * B / c₀ ≤ r := (le_max_right _ _).trans hp
  set q : ℝ × ℝ := r⁻¹ • p
  have hqS : q ∈ S := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    exact inv_mul_cancel₀ hr_pos.ne'
  have hp1 : p.1 = r * q.1 := by
    simp [q, mul_inv_cancel_left₀ hr_pos.ne']
  have hp2 : p.2 = r * q.2 := by
    simp [q, mul_inv_cancel_left₀ hr_pos.ne']
  have hdecomp :
      MvPolynomial.aeval ![p.1, p.2] f =
        (∑ i ∈ Finset.range d,
          r ^ i * MvPolynomial.aeval ![q.1, q.2] (MvPolynomial.homogeneousComponent i f)) +
          r ^ d * MvPolynomial.aeval ![q.1, q.2] (MvPolynomial.homogeneousComponent d f) := by
    rw [hp1, hp2]
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := f)]
    rw [map_sum, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact OMA.R_mo_45511_R1.aeval_homogeneousComponent_smul f i r q.1 q.2
    · exact OMA.R_mo_45511_R1.aeval_homogeneousComponent_smul f d r q.1 q.2
  have hlead : r ^ d * c₀ ≤
      r ^ d * MvPolynomial.aeval ![q.1, q.2] (MvPolynomial.homogeneousComponent d f) := by
    have hq_min : c₀ ≤ MvPolynomial.aeval ![q.1, q.2] (MvPolynomial.homogeneousComponent d f) :=
      hp₀_min hqS
    exact mul_le_mul_of_nonneg_left hq_min (pow_nonneg hr_pos.le _)
  have hlow : -(r ^ (d - 1) * B) ≤
      ∑ i ∈ Finset.range d,
        r ^ i * MvPolynomial.aeval ![q.1, q.2] (MvPolynomial.homogeneousComponent i f) := by
    have hq_max : Q q ≤ B := hp₁_max hqS
    have hsum_le :
        -(r ^ (d - 1) * Q q) ≤
          ∑ i ∈ Finset.range d,
            r ^ i * MvPolynomial.aeval ![q.1, q.2] (MvPolynomial.homogeneousComponent i f) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ≤ d - 1 := by
        have := Finset.mem_range.mp hi
        omega
      have hpow : r ^ i ≤ r ^ (d - 1) := pow_le_pow_right₀ hr1 hi'
      have h1 : -(r ^ i * |MvPolynomial.aeval ![q.1, q.2] (MvPolynomial.homogeneousComponent i f)|) ≤
          r ^ i * MvPolynomial.aeval ![q.1, q.2] (MvPolynomial.homogeneousComponent i f) := by
        have habs : -|MvPolynomial.aeval ![q.1, q.2] (MvPolynomial.homogeneousComponent i f)| ≤
            MvPolynomial.aeval ![q.1, q.2] (MvPolynomial.homogeneousComponent i f) :=
          neg_abs_le _
        have := mul_le_mul_of_nonneg_left habs (pow_nonneg hr_pos.le i)
        linarith
      have h2 : r ^ i * |MvPolynomial.aeval ![q.1, q.2] (MvPolynomial.homogeneousComponent i f)| ≤
          r ^ (d - 1) * |MvPolynomial.aeval ![q.1, q.2] (MvPolynomial.homogeneousComponent i f)| := by
        gcongr
      linarith
    have hQB : r ^ (d - 1) * Q q ≤ r ^ (d - 1) * B :=
      mul_le_mul_of_nonneg_left hq_max (pow_nonneg hr_pos.le _)
    linarith
  have hd_pos : 0 < d := by omega
  have hpow_split : r ^ d = r ^ (d - 1) * r := by
    rw [← pow_succ, Nat.sub_add_cancel hd_pos]
  have hB_le : B ≤ (c₀ / 2) * r := by
    have hmul : 2 * B ≤ r * c₀ := by
      have := mul_le_mul_of_nonneg_right hr_ge hc₀_pos.le
      rwa [div_mul_cancel₀ _ hc₀_pos.ne'] at this
    linarith
  have hpow4 : r ^ 4 ≤ r ^ d := pow_le_pow_right₀ hr1 hd4
  have hcoerc : (c₀ / 2) * r ^ d ≤ r ^ d * c₀ - r ^ (d - 1) * B := by
    have hrpow_nonneg : 0 ≤ r ^ (d - 1) := pow_nonneg hr_pos.le _
    have hdiff : (c₀ / 2) * r ≤ r * c₀ - B := by linarith
    have := mul_le_mul_of_nonneg_left hdiff hrpow_nonneg
    calc
      (c₀ / 2) * r ^ d = r ^ (d - 1) * ((c₀ / 2) * r) := by rw [hpow_split]; ring
      _ ≤ r ^ (d - 1) * (r * c₀ - B) := this
      _ = r ^ d * c₀ - r ^ (d - 1) * B := by rw [hpow_split]; ring
  have hfinal4 : (c₀ / 2) * r ^ 4 ≤ (c₀ / 2) * r ^ d :=
    mul_le_mul_of_nonneg_left hpow4 (half_pos hc₀_pos).le
  linarith

private lemma valueCount_le_box (f : MvPolynomial (Fin 2) ℚ) (n M : ℕ)
    (hbound : ∀ x y : ℤ, ∀ m : ℕ, m ≤ n → OMA.S_mo_45511.evalAt f x y = (m : ℚ) →
      -(M : ℤ) ≤ x ∧ x ≤ (M : ℤ) ∧ -(M : ℤ) ≤ y ∧ y ≤ (M : ℤ)) :
    OMA.S_mo_45511.valueCount f n ≤ (2 * M + 1) ^ 2 := by
  set I : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  set box : Finset (ℤ × ℤ) := I ×ˢ I
  let φ : { m : ℕ // m ≤ n ∧ ∃ x y : ℤ, OMA.S_mo_45511.evalAt f x y = (m : ℚ) } →
      { p : ℤ × ℤ // p ∈ box } := fun m =>
    let x : ℤ := Classical.choose m.2.2
    let y : ℤ := Classical.choose (Classical.choose_spec m.2.2)
    have hxy : OMA.S_mo_45511.evalAt f x y = (m.1 : ℚ) :=
      Classical.choose_spec (Classical.choose_spec m.2.2)
    have hmem : (x, y) ∈ box := by
      obtain ⟨hx1, hx2, hy1, hy2⟩ := hbound x y m.1 m.2.1 hxy
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hx2⟩, Finset.mem_Icc.mpr ⟨hy1, hy2⟩⟩
    ⟨(x, y), hmem⟩
  have hinj : Function.Injective φ := by
    intro a b hab
    have hpair : (φ a).1 = (φ b).1 := congrArg Subtype.val hab
    have ha : OMA.S_mo_45511.evalAt f (φ a).1.1 (φ a).1.2 = (a.1 : ℚ) :=
      Classical.choose_spec (Classical.choose_spec a.2.2)
    have hb : OMA.S_mo_45511.evalAt f (φ b).1.1 (φ b).1.2 = (b.1 : ℚ) :=
      Classical.choose_spec (Classical.choose_spec b.2.2)
    rw [hpair] at ha
    have heq : (a.1 : ℚ) = (b.1 : ℚ) := ha.symm.trans hb
    exact Subtype.ext (Nat.cast_injective heq)
  have hcard_le : OMA.S_mo_45511.valueCount f n ≤ Nat.card { p : ℤ × ℤ // p ∈ box } := by
    simpa [OMA.S_mo_45511.valueCount] using Nat.card_le_card_of_injective φ hinj
  have hI_card : I.card = 2 * M + 1 := by
    simp only [I, Int.card_Icc]
    omega
  have hbox_card : Nat.card { p : ℤ × ℤ // p ∈ box } = (2 * M + 1) ^ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_product, hI_card, sq]
  omega

end OMA.P_mo_45511_R1_H1

theorem OMA.solution : OMA.R_mo_45511_R1.H1 := by
  intro f _hf hd4 hpos
  obtain ⟨c, R, hc_pos, hR1, hcoerc⟩ :=
    OMA.P_mo_45511_R1_H1.exists_coercive_quartic_bound f hd4 hpos
  refine Asymptotics.IsBigO.of_bound (25 * Real.sqrt (1 / c)) ?_
  rw [Filter.eventually_atTop]
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (c * R ^ 4)
  refine ⟨max 3 N₀, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hnN₀ : N₀ ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  have hncR : c * R ^ 4 ≤ (n : ℝ) := by
    have : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN₀
    linarith
  set t : ℝ := Real.sqrt (Real.sqrt ((n : ℝ) / c))
  have hdiv_nonneg : 0 ≤ (n : ℝ) / c := div_nonneg hn_pos.le hc_pos.le
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have ht_ge_R : R ≤ t := by
    have hR0 : 0 ≤ R := by linarith
    have hR4_le : R ^ 4 ≤ (n : ℝ) / c := by
      rw [le_div_iff₀ hc_pos]
      linarith
    have hR2_le : R ^ 2 ≤ Real.sqrt ((n : ℝ) / c) := by
      rw [Real.le_sqrt (sq_nonneg R) hdiv_nonneg]
      calc
        (R ^ 2) ^ 2 = R ^ 4 := by ring
        _ ≤ (n : ℝ) / c := hR4_le
    exact (Real.le_sqrt hR0 (Real.sqrt_nonneg _)).mpr hR2_le
  have ht_ge_1 : 1 ≤ t := hR1.trans ht_ge_R
  set M : ℕ := Nat.ceil t
  have hM_ge_t : t ≤ (M : ℝ) := Nat.le_ceil t
  have hM_le : (M : ℝ) ≤ t + 1 := (Nat.ceil_lt_add_one ht_nonneg).le
  have hbox_bound : OMA.S_mo_45511.valueCount f n ≤ (2 * M + 1) ^ 2 := by
    refine OMA.P_mo_45511_R1_H1.valueCount_le_box f n M fun x y m hm hval => ?_
    set p : ℝ × ℝ := ((x : ℝ), (y : ℝ))
    have hp_le_t : ‖p‖ ≤ t := by
      by_cases hpR : R ≤ ‖p‖
      · have hco := hcoerc p hpR
        have heval : MvPolynomial.aeval ![p.1, p.2] f = (m : ℝ) := by
          have := OMA.R_mo_45511_R1.aeval_int_eq_cast_evalAt f x y
          rw [this, hval]
          norm_cast
        have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
        have hp4 : ‖p‖ ^ 4 ≤ (n : ℝ) / c := by
          rw [le_div_iff₀ hc_pos]
          linarith
        have hp2 : ‖p‖ ^ 2 ≤ Real.sqrt ((n : ℝ) / c) := by
          rw [Real.le_sqrt (sq_nonneg _) hdiv_nonneg]
          calc
            (‖p‖ ^ 2) ^ 2 = ‖p‖ ^ 4 := by ring
            _ ≤ (n : ℝ) / c := hp4
        exact (Real.le_sqrt (norm_nonneg p) (Real.sqrt_nonneg _)).mpr hp2
      · push Not at hpR
        exact hpR.le.trans ht_ge_R
    have hp_le_M : ‖p‖ ≤ (M : ℝ) := hp_le_t.trans hM_ge_t
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hp_le_M
    have hx_abs : |(x : ℝ)| ≤ (M : ℝ) := (le_max_left _ _).trans hp_le_M
    have hy_abs : |(y : ℝ)| ≤ (M : ℝ) := (le_max_right _ _).trans hp_le_M
    rw [abs_le] at hx_abs hy_abs
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact_mod_cast hx_abs.1
    · exact_mod_cast hx_abs.2
    · exact_mod_cast hy_abs.1
    · exact_mod_cast hy_abs.2
  have hvc_le : (OMA.S_mo_45511.valueCount f n : ℝ) ≤ 25 * Real.sqrt (1 / c) * Real.sqrt (n : ℝ) := by
    have h1 : (OMA.S_mo_45511.valueCount f n : ℝ) ≤ (2 * (M : ℝ) + 1) ^ 2 := by
      exact_mod_cast hbox_bound
    have h2 : 2 * (M : ℝ) + 1 ≤ 5 * t := by linarith
    have h3 : (2 * (M : ℝ) + 1) ^ 2 ≤ (5 * t) ^ 2 := by
      have hpos_lhs : 0 ≤ 2 * (M : ℝ) + 1 := by positivity
      nlinarith
    have h4 : (5 * t) ^ 2 = 25 * Real.sqrt ((n : ℝ) / c) := by
      rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
      ring
    have h5 : Real.sqrt ((n : ℝ) / c) = Real.sqrt (1 / c) * Real.sqrt (n : ℝ) := by
      rw [show (n : ℝ) / c = (1 / c) * (n : ℝ) by ring, Real.sqrt_mul (by positivity)]
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hsqrt_log_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
    rw [le_div_iff₀ hsqrt_log_pos]
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := Real.log_le_self hn_pos.le
    have hsqrt_log_le : Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt hlog_le
    calc
      Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ))
          ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_log_le (Real.sqrt_nonneg _)
      _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hC_nonneg : 0 ≤ 25 * Real.sqrt (1 / c) := by positivity
  have hrhs_nonneg : 0 ≤ (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) :=
    div_nonneg hn_pos.le hsqrt_log_pos.le
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nonneg]
  calc
    (OMA.S_mo_45511.valueCount f n : ℝ)
        ≤ 25 * Real.sqrt (1 / c) * Real.sqrt (n : ℝ) := hvc_le
    _ ≤ 25 * Real.sqrt (1 / c) * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hsqrt_le hC_nonneg
