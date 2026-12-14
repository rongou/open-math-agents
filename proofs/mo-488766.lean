import OMAStatements.S_mo_488766

theorem OMA.solution : type_of% @OMA.S_mo_488766.main := by
  intro a b s hsb hba
  have hbs_pos : 0 < b - s := sub_pos.mpr hsb
  have hab_pos : 0 < a - b := sub_pos.mpr hba
  have has_pos : 0 < a - s := sub_pos.mpr (lt_trans hsb hba)
  have hbs_ne : b - s ≠ 0 := ne_of_gt hbs_pos
  have hab_ne : a - b ≠ 0 := ne_of_gt hab_pos
  have hba_ne : b - a ≠ 0 := ne_of_lt (sub_neg.mpr hba)
  have has_ne : a - s ≠ 0 := ne_of_gt has_pos
  have hsqrt_bs_pos : 0 < Real.sqrt (b - s) := Real.sqrt_pos.mpr hbs_pos
  have hsqrt_ab_pos : 0 < Real.sqrt (a - b) := Real.sqrt_pos.mpr hab_pos
  have hsqrt_bs_ne : Real.sqrt (b - s) ≠ 0 := ne_of_gt hsqrt_bs_pos
  have hsqrt_ab_ne : Real.sqrt (a - b) ≠ 0 := ne_of_gt hsqrt_ab_pos
  have hsq_bs : Real.sqrt (b - s) ^ 2 = b - s := Real.sq_sqrt (le_of_lt hbs_pos)
  have hsq_ab : Real.sqrt (a - b) ^ 2 = a - b := Real.sq_sqrt (le_of_lt hab_pos)
  -- Derivative of sqrt (b - s)
  have hd_sub : HasDerivAt (fun x => b - x) (-1) s := by
    have h := (hasDerivAt_const s b).sub (hasDerivAt_id s)
    exact h.congr_deriv (by ring)
  have hd_sqrt : HasDerivAt (fun x => Real.sqrt (b - x)) (-1 / (2 * Real.sqrt (b - s))) s := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hd_sub.sqrt hbs_ne
  -- Derivative of first term
  have hd_ratio : HasDerivAt (fun x => Real.sqrt (b - x) / Real.sqrt (a - b))
      ((-1 / (2 * Real.sqrt (b - s))) / Real.sqrt (a - b)) s :=
    hd_sqrt.div_const (Real.sqrt (a - b))
  have hd_atan : HasDerivAt (fun x => Real.arctan (Real.sqrt (b - x) / Real.sqrt (a - b)))
      ((1 + (Real.sqrt (b - s) / Real.sqrt (a - b)) ^ 2)⁻¹ *
        ((-1 / (2 * Real.sqrt (b - s))) / Real.sqrt (a - b))) s := by
    have h1 := (Real.hasDerivAt_arctan (Real.sqrt (b - s) / Real.sqrt (a - b))).comp s hd_ratio
    exact h1.congr_deriv (by ring)
  have hd_t1 : HasDerivAt
      (fun x => (a ^ 2 - 8 * a * b - 8 * b ^ 2 + 15) *
        Real.arctan (Real.sqrt (b - x) / Real.sqrt (a - b)) /
        (4 * (a - b) ^ 3 * Real.sqrt (a - b)))
      ((a ^ 2 - 8 * a * b - 8 * b ^ 2 + 15) *
        ((1 + (Real.sqrt (b - s) / Real.sqrt (a - b)) ^ 2)⁻¹ *
          ((-1 / (2 * Real.sqrt (b - s))) / Real.sqrt (a - b))) /
        (4 * (a - b) ^ 3 * Real.sqrt (a - b))) s :=
    (hd_atan.const_mul _).div_const _
  -- Derivative of numerator of second term
  have hd_num : HasDerivAt
      (fun x => a ^ 3 * (b - x) + a ^ 2 * ((2 * b - x) * (7 * b + x) - 8) +
        a * (b * (8 * x * (x - 3 * b) - 9) + 25 * x) +
        (8 * b ^ 2 - 15) * x ^ 2 + 2 * b ^ 2 + 5 * b * x)
      (-a ^ 3 + a ^ 2 * (-5 * b - 2 * s) + a * (b * (16 * s - 24 * b) + 25) +
        2 * (8 * b ^ 2 - 15) * s + 5 * b) s := by
    have h1 : HasDerivAt (fun x => a ^ 3 * (b - x)) (-a ^ 3) s :=
      (hd_sub.const_mul (a ^ 3)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x => a ^ 2 * ((2 * b - x) * (7 * b + x) - 8))
        (a ^ 2 * (-5 * b - 2 * s)) s := by
      have ha : HasDerivAt (fun x => 2 * b - x) (-1) s :=
        ((hasDerivAt_const s (2 * b)).sub (hasDerivAt_id s)).congr_deriv (by ring)
      have hb : HasDerivAt (fun x => 7 * b + x) 1 s :=
        ((hasDerivAt_const s (7 * b)).add (hasDerivAt_id s)).congr_deriv (by ring)
      exact (((ha.mul hb).sub_const 8).const_mul (a ^ 2)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun x => a * (b * (8 * x * (x - 3 * b) - 9) + 25 * x))
        (a * (b * (16 * s - 24 * b) + 25)) s := by
      have ha : HasDerivAt (fun x => 8 * x) 8 s :=
        ((hasDerivAt_id s).const_mul 8).congr_deriv (by ring)
      have hb : HasDerivAt (fun x => x - 3 * b) 1 s :=
        ((hasDerivAt_id s).sub_const (3 * b)).congr_deriv (by ring)
      have hc : HasDerivAt (fun x => 25 * x) 25 s :=
        ((hasDerivAt_id s).const_mul 25).congr_deriv (by ring)
      exact (((((ha.mul hb).sub_const 9).const_mul b).add hc).const_mul a).congr_deriv (by ring)
    have h4 : HasDerivAt (fun x => (8 * b ^ 2 - 15) * x ^ 2) (2 * (8 * b ^ 2 - 15) * s) s :=
      ((hasDerivAt_pow 2 s).const_mul (8 * b ^ 2 - 15)).congr_deriv (by ring)
    have h5 : HasDerivAt (fun x => 5 * b * x) (5 * b) s :=
      ((hasDerivAt_id s).const_mul (5 * b)).congr_deriv (by ring)
    exact (((((h1.add h2).add h3).add h4).add_const (2 * b ^ 2)).add h5).congr_deriv (by ring)
  -- Derivative of denominator of second term
  have hd_den : HasDerivAt
      (fun x => 4 * (b - a) ^ 3 * (a - x) ^ 2 * Real.sqrt (b - x))
      (4 * (b - a) ^ 3 * (-2 * (a - s) * Real.sqrt (b - s) +
        (a - s) ^ 2 * (-1 / (2 * Real.sqrt (b - s))))) s := by
    have ha : HasDerivAt (fun x => a - x) (-1) s :=
      ((hasDerivAt_const s a).sub (hasDerivAt_id s)).congr_deriv (by ring)
    have ha2 : HasDerivAt (fun x => (a - x) ^ 2) (-2 * (a - s)) s :=
      (ha.pow 2).congr_deriv (by ring)
    have hm : HasDerivAt (fun x => 4 * (b - a) ^ 3 * ((a - x) ^ 2 * Real.sqrt (b - x)))
        (4 * (b - a) ^ 3 * (-2 * (a - s) * Real.sqrt (b - s) +
          (a - s) ^ 2 * (-1 / (2 * Real.sqrt (b - s))))) s :=
      ((ha2.mul hd_sqrt).const_mul (4 * (b - a) ^ 3)).congr_deriv (by ring)
    simpa [mul_assoc] using hm
  have hden_ne : 4 * (b - a) ^ 3 * (a - s) ^ 2 * Real.sqrt (b - s) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hba_ne))
      (pow_ne_zero 2 has_ne)) hsqrt_bs_ne
  have hd_t2 := hd_num.div hd_den hden_ne
  have hd_all : HasDerivAt (OMA.S_mo_488766.antideriv a b) _ s := hd_t1.add hd_t2
  refine hd_all.congr_deriv ?_
  have h1_pos : 1 + (Real.sqrt (b - s) / Real.sqrt (a - b)) ^ 2 = (a - s) / (a - b) := by
    rw [div_pow, hsq_bs, hsq_ab]
    field_simp [hab_ne]
    ring
  rw [h1_pos]
  have h1_ne : (a - s) / (a - b) ≠ 0 := div_ne_zero has_ne hab_ne
  field_simp [hbs_ne, hab_ne, hba_ne, has_ne, hsqrt_bs_ne, hsqrt_ab_ne, h1_ne]
  have hsq_ab' : Real.sqrt (-b + a) ^ 2 = -b + a := by
    rw [neg_add_eq_sub]; exact hsq_ab
  ring_nf
  simp only [hsq_bs, hsq_ab']
  ring
