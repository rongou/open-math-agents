import OMAStatements.S_oeis_a172470

namespace A172470Proof
open Real OMA.S_oeis_a172470

noncomputable abbrev shift (n : ℕ) : ℝ := 2 * π * (n : ℝ)
noncomputable abbrev scalar (v : ℝ) : ℝ := v * exp (-(v * cos v / sin v)) / sin v
noncomputable abbrev arg (n : ℕ) : ℝ := ((n:ℝ)+2)/log 2
noncomputable abbrev phase (n : ℕ) : ℝ := Int.fract (arg n)
noncomputable abbrev width (n : ℕ) (v : ℝ) : ℝ := arg n - (v/(2*π*log 2)+5/2)
noncomputable abbrev c : ℝ := 7/(4*log 2)-5/2
noncomputable abbrev alpha : ℝ := 13 - 9/log 2
noncomputable abbrev beta : ℝ := 52/log 2 - 75
abbrev Term := qualifyingIndex

lemma loglo : (69/100 : ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
lemma logpos : 0 < log 2 := by linarith [loglo]
lemma recip : (1.442695 : ℝ) < 1/log 2 ∧ 1/log 2 < (1.442696 : ℝ) := by
  constructor
  · apply (lt_div_iff₀ logpos).2
    nlinarith [Real.log_two_lt_d9]
  · apply (div_lt_iff₀ logpos).2
    nlinarith [Real.log_two_gt_d9]

lemma constants : 0 < alpha ∧ alpha < beta ∧ beta < c ∧ (31/1000 : ℝ) < 2*alpha ∧ c < 1/40 := by
  have hr := recip
  have hc : c = (7/4:ℝ)*(1/log 2)-5/2 := by dsimp [c]; ring
  rw [hc]
  have ha : alpha = 13 - 9*(1/log 2) := by dsimp [alpha]; ring
  have hb : beta = 52*(1/log 2) - 75 := by dsimp [beta]; ring
  rw [ha, hb]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hr.1, hr.2]

lemma exp_cert {x C : ℝ} (hx : 0 ≤ x)
    (hc : C < ∑ k ∈ Finset.range 8, x ^ k / (Nat.factorial k : ℝ)) : C < exp x :=
  hc.trans_le (Real.sum_le_exp_of_nonneg hx 8)

lemma scalar_small {v V d : ℝ} (hV : V ≤ v) (hd : 0 < d)
    (h0 : 1 ≤ V*d) (hb : 3*V*(1+d) < exp (V*d))
    (hs : 0 < sin v) (hc : 0 ≤ cos v) (hcut : d ≤ cos v / sin v) :
    scalar v < 1/3 := by
  let x := V*d
  let y := v * cos v / sin v
  have hVp : 0 < V := by
    by_contra! hh
    linarith [mul_nonpos_of_nonpos_of_nonneg hh hd.le]
  have hv : 0 ≤ v := hVp.le.trans hV
  have hyv : v*d ≤ y := by
    rw [show y = v*(cos v/sin v) by dsimp [y]; ring]
    exact mul_le_mul_of_nonneg_left hcut hv
  have hxy : x ≤ y := (mul_le_mul_of_nonneg_right hV hd.le).trans hyv
  have hx : 1 ≤ x := h0
  have he : exp x * (1 + (y-x)) ≤ exp y := calc
    _ ≤ exp x * exp (y-x) := mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp (y-x)) (Real.exp_pos _).le
    _ = exp y := by rw [← Real.exp_add]; congr 1; ring
  have hm : y ≤ x * (1+(y-x)) := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hxy)]
  have hb' : 3*(1+1/d)*x < exp x := by
    convert hb using 1
    dsimp [x]
    field_simp
    ring
  have hyexp : 3*(1+1/d)*y < exp y := calc
    _ ≤ 3*(1+1/d)*(x*(1+(y-x))) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = (3*(1+1/d)*x)*(1+(y-x)) := by ring
    _ < exp x * (1+(y-x)) := mul_lt_mul_of_pos_right hb' (by linarith)
    _ ≤ _ := he
  have hsum : 1 ≤ sin v + cos v := by
    nlinarith [Real.sin_sq_add_cos_sq v, mul_nonneg hs.le hc, sq_nonneg (sin v + cos v - 1)]
  have hys : y * sin v = v * cos v := by dsimp [y]; field_simp
  have hvs : v / sin v ≤ v + y := by
    apply (div_le_iff₀ hs).2
    nlinarith [mul_nonneg hv (sub_nonneg.mpr hsum)]
  have hlast : v + y ≤ (1+1/d)*y := by
    have := (le_div_iff₀ hd).2 hyv
    calc
      v+y ≤ y/d+y := by linarith
      _ = _ := by ring
  change v * exp (-y) / sin v < _
  rw [show v * exp (-y) / sin v = (v / sin v) * exp (-y) by ring, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_lt_iff₀ (Real.exp_pos _)).2
  linarith [hvs.trans hlast]

lemma trig_sub (n : ℕ) (v : ℝ) : sin (v - shift n) = sin v ∧ cos (v - shift n) = cos v := by
  constructor
  · simpa [shift, mul_comm, mul_left_comm, mul_assoc] using Real.sin_sub_nat_mul_two_pi v n
  · simpa [shift, mul_comm, mul_left_comm, mul_assoc] using Real.cos_sub_nat_mul_two_pi v n

lemma sin_strip {n : ℕ} {v : ℝ} (hlo : shift n < v) (hhi : v ≤ shift n + π/2) : 0 < sin v := by
  rw [← (trig_sub n v).1]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])

lemma cot_complex {v : ℝ} (hs : sin v ≠ 0) :
    (⟨-(v*cos v/sin v), v⟩ : ℂ) * Complex.exp ⟨-(v*cos v/sin v), v⟩ = Complex.ofReal (-(scalar v)) := by
  have htrig := Real.sin_sq_add_cos_sq v
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im, Complex.ofReal_re, Complex.ofReal_im, scalar] <;>
    field_simp [hs]
  · linear_combination -v * htrig
  · ring

lemma scalar_eq {z : ℂ} (hs : 0 < sin z.im) (hz : z * Complex.exp z = Complex.ofReal (-(log 2)/2)) :
    scalar z.im = log 2/2 := by
  have he := congrArg Complex.im hz
  simp only [Complex.mul_im, Complex.exp_re, Complex.exp_im, Complex.ofReal_im] at he
  have hzero : (z.re * sin z.im + z.im * cos z.im) * exp z.re = 0 := by linear_combination he
  have hre : z.re = -(z.im * cos z.im / sin z.im) := by
    have h := (mul_eq_zero.mp hzero).resolve_right (Real.exp_ne_zero _)
    field_simp [hs.ne']
    linarith
  have heq : z = ⟨-(z.im * cos z.im / sin z.im), z.im⟩ := Complex.ext hre rfl
  have heq' := cot_complex (v := z.im) hs.ne'
  rw [← heq, hz] at heq'
  have h := congrArg Complex.re heq'
  simp only [Complex.ofReal_re] at h
  linarith

lemma cutoff {n N : ℕ} {v d : ℝ} (hn : N ≤ n) (hlo : shift n < v)
    (hhi : v < shift n + π/2) (he : scalar v = log 2/2)
    (hd : 0 < d) (h0 : 1 ≤ (6*(N:ℝ))*d)
    (hb : 3*(6*(N:ℝ))*(1+d) < exp ((6*(N:ℝ))*d)) : shift n + π/2 - v < d := by
  obtain ⟨hs, hc⟩ := trig_sub n v
  have ht : 0 < v - shift n := by linarith
  have ht' : v - shift n < π/2 := by linarith
  have hsin := sin_strip hlo hhi.le
  have hcos : 0 ≤ cos v := hc ▸ (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht'⟩).le
  have htang := Real.le_tan (show 0 ≤ π/2 - (v - shift n) by linarith) (show π/2 - (v - shift n) < π/2 by linarith)
  rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, hs, hc] at htang
  have hN : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hV : 6*(N:ℝ) ≤ v := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (show 0 ≤ 2*π-6 by linarith [Real.pi_gt_three])]
  by_contra! hh
  have hh' : d ≤ cos v / sin v := by linarith
  have hx := scalar_small hV hd h0 hb hsin hcos hh'
  linarith [loglo]

lemma branch {n : ℕ} (hn : 0 < n) :
    ∃ v, shift n < v ∧ v < shift n + π/2 ∧ scalar v = log 2/2 := by
  let a := shift n + π/4
  let b := shift n + π/2
  have hab : a ≤ b := by dsimp [a,b]; linarith [Real.pi_pos]
  have has : shift n < a := by dsimp [a]; linarith [Real.pi_pos]
  have hs : ∀ v ∈ Set.Icc a b, 0 < sin v := fun v hv => sin_strip (has.trans_le hv.1) hv.2
  have hcont : ContinuousOn scalar (Set.Icc a b) := by
    have hsin := Real.continuous_sin.continuousOn (s := Set.Icc a b)
    have hcos := Real.continuous_cos.continuousOn (s := Set.Icc a b)
    have hquot := ((continuous_id.continuousOn.mul hcos).div hsin (fun v hv => (hs v hv).ne')).neg
    exact (continuous_id.continuousOn.mul (Real.continuous_exp.comp_continuousOn hquot)).div hsin (fun v hv => (hs v hv).ne')
  have han : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have h6 : 6 ≤ shift n := by
    dsimp [shift]
    nlinarith [mul_nonneg (sub_nonneg.mpr han) (show 0 ≤ 2*π by positivity), Real.pi_gt_three]
  have hsa : 0 < sin a := hs a ⟨le_rfl, hab⟩
  have heq : sin a = cos a := by
    rw [← (trig_sub n a).1, ← (trig_sub n a).2, show a - shift n = π/4 by dsimp [a]; ring]
    rw [← Real.sin_pi_div_two_sub, show π/2-π/4 = π/4 by ring]
  have hsmall : scalar a < log 2 / 2 := by
    have hexp : 3*(6:ℝ)*(1+1) < exp (6*1) := by
      apply exp_cert (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have h := scalar_small (h6.trans has.le) (d := 1) (by norm_num) (by norm_num) hexp hsa (heq ▸ hsa.le) (by rw [← heq, div_self hsa.ne'])
    linarith [loglo]
  have hlarge : log 2 / 2 < scalar b := by
    have hsb := (trig_sub n b).1
    have hcb := (trig_sub n b).2
    rw [show b-shift n = π/2 by dsimp [b]; ring, Real.sin_pi_div_two] at hsb
    rw [show b-shift n = π/2 by dsimp [b]; ring, Real.cos_pi_div_two] at hcb
    simp only [scalar, ← hsb, ← hcb, mul_zero, neg_zero, Real.exp_zero, mul_one, div_one]
    dsimp [b]
    linarith [Real.log_two_lt_d9, Real.pi_pos]
  obtain ⟨v, hv, he⟩ := (intermediate_value_Icc hab hcont) ⟨hsmall.le, hlarge.le⟩
  refine ⟨v, has.trans_le hv.1, lt_of_le_of_ne hv.2 ?_, he⟩
  rintro rfl
  linarith

noncomputable def slope (v : ℝ) : ℝ := exp (-(v*cos v/sin v)) *
    ((v*cos v-sin v)^2+(v*sin v)^2) / sin v^3

lemma deriv_scalar (v : ℝ) (hs : sin v ≠ 0) : HasDerivAt scalar (slope v) v := by
  have hv : HasDerivAt (fun x : ℝ => x) 1 v := hasDerivAt_id v
  have hz : HasDerivAt (fun x : ℝ => x * cos x / sin x)
      (cos v / sin v - v / sin v ^ 2) v := by
    apply ((hv.mul (hasDerivAt_cos v)).div (hasDerivAt_sin v) hs).congr_deriv
    dsimp
    field_simp [hs]
    linear_combination -v * Real.sin_sq_add_cos_sq v
  have hnum : (v*cos v-sin v)^2+(v*sin v)^2 = sin v^2-2*v*cos v*sin v+v^2 := by
    linear_combination v^2 * Real.sin_sq_add_cos_sq v
  apply ((hv.mul hz.neg.exp).div (hasDerivAt_sin v) hs).congr_deriv
  dsimp [slope]
  rw [hnum]
  field_simp [hs]
  ring

lemma mono_scalar (n : ℕ) : StrictMonoOn scalar (Set.Ioo (shift n) (shift n + π/2)) := by
  have hd (v : ℝ) (hv : v ∈ Set.Ioo (shift n) (shift n+π/2)) :=
    deriv_scalar v (sin_strip hv.1 hv.2.le).ne'
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun v hv => (hd v hv).continuousAt.continuousWithinAt)
  intro v hv
  have hv' : v ∈ Set.Ioo (shift n) (shift n+π/2) := by simpa using hv
  rw [(hd v hv').deriv]
  have hs := sin_strip hv'.1 hv'.2.le
  have hp : 0 < v := (show 0 ≤ shift n by positivity).trans_lt hv'.1
  exact div_pos (mul_pos (Real.exp_pos _) (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (mul_pos hp hs)))) (pow_pos hs 3)

lemma of_coords (u v : ℝ) : ((u : ℂ) + (v : ℂ) * Complex.I) = ⟨u,v⟩ := by
  apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

lemma branch_spec {n : ℕ} (hn : 0 < n) : shift n < branchImag n ∧ branchImag n < shift n+π/2 ∧ scalar (branchImag n) = log 2/2 := by
  obtain ⟨v, hv, hv', he⟩ := branch hn
  let S := {w : ℝ | shift n < w ∧ w < shift n+π/2 ∧ ∃ u : ℝ,
    ((u : ℂ) + (w : ℂ) * Complex.I) * Complex.exp ((u : ℂ) + (w : ℂ) * Complex.I) = (-(log 2)/2 : ℂ)}
  have hm : v ∈ S := by
    refine ⟨hv, hv', -(v*cos v/sin v), ?_⟩
    rw [of_coords, cot_complex (sin_strip hv hv'.le).ne', he]
    push_cast
    ring
  have hS : S = {v} := by
    ext w
    constructor
    · intro hw
      obtain ⟨hlo, hhi, u, hu⟩ := hw
      rw [of_coords] at hu
      have hh : scalar w = log 2/2 := by
        apply scalar_eq (z := ⟨u,w⟩) (sin_strip hlo hhi.le)
        push_cast
        exact hu
      exact Set.mem_singleton_iff.mpr ((mono_scalar n).injOn ⟨hlo,hhi⟩ ⟨hv,hv'⟩ (hh.trans he.symm))
    · rintro hw
      rcases Set.mem_singleton_iff.mp hw with rfl
      exact hm
  have h : branchImag n = v := by
    change sInf S = v
    rw [hS, csInf_singleton]
  rw [h]
  exact ⟨hv, hv', he⟩

lemma width_id (n : ℕ) (v : ℝ) : width n v = c + (shift n+π/2-v)/(2*π*log 2) := by
  dsimp [width, arg, c, shift]
  field_simp [logpos.ne', Real.pi_ne_zero]
  ring

lemma width_lo {n : ℕ} {v : ℝ} (hv : v < shift n + π/2) : c < width n v := by
  rw [width_id]
  have : 0 < (shift n+π/2-v)/(2*π*log 2) := div_pos (by linarith) (by positivity)
  linarith

lemma width_hi {n : ℕ} {v : ℝ} (hv : shift n < v) : width n v < 1 := by
  have h : (n:ℝ)/log 2 < v/(2*π*log 2) := by
    apply (lt_div_iff₀ (by positivity : 0 < 2*π*log 2)).2
    rwa [show (n:ℝ)/log 2 * (2*π*log 2) = shift n by dsimp [shift]; field_simp]
  have hi : (2:ℝ)/log 2 < 3 := (div_lt_iff₀ logpos).2 (by linarith [loglo])
  dsimp [width, arg]
  rw [add_div]
  linarith

lemma width_cut {n N : ℕ} {v d b : ℝ} (hn : N ≤ n) (hlo : shift n < v)
    (hhi : v < shift n + π/2) (he : scalar v = log 2/2)
    (hd : 0 < d) (h0 : 1 ≤ (6*(N:ℝ))*d)
    (hb : 3*(6*(N:ℝ))*(1+d) < ∑ k ∈ Finset.range 8, ((6*(N:ℝ))*d) ^ k / (Nat.factorial k : ℝ))
    (hb' : (1/40:ℝ)+(7/30)*d ≤ b) : width n v < b := by
  have hh := cutoff hn hlo hhi he hd h0 (exp_cert (by linarith) hb)
  have hden : 0 < 2*π*log 2 := by positivity
  have hrat : 1 / (2*π*log 2) < 7/30 := by
    apply (div_lt_iff₀ hden).2
    have hp := mul_lt_mul_of_pos_right Real.pi_gt_d2 logpos
    nlinarith [loglo]
  have h := mul_lt_mul_of_pos_left hrat hd
  rw [mul_one_div] at h
  rw [width_id]
  linarith [div_lt_div_of_pos_right hh hden, constants.2.2.2.2]

lemma floor_iff {a x : ℝ} (hx : x < 1) :
    (⌊a⌋ - 2 - ⌊a - 2 - x⌋ = (1 : ℤ)) ↔ Int.fract a < x := by
  have h : (⌊a⌋ - 2 - ⌊a - 2 - x⌋ = (1 : ℤ)) ↔ ⌊a - 2 - x⌋ = ⌊a⌋ - 3 := by omega
  rw [h, Int.floor_eq_iff]
  push_cast
  have hn := Int.fract_nonneg a
  unfold Int.fract at *
  constructor
  · intro h
    linarith [h.2]
  · intro h
    constructor <;> linarith

lemma qual_iff {n : ℕ} (hn : 0 < n) : Term n ↔ phase n < width n (branchImag n) := by
  have h := floor_iff (a := arg n) (width_hi (branch_spec hn).1)
  have he : arg n - 2 - width n (branchImag n) = branchImag n / (2*π*log 2) + 1/2 := by
    dsimp [width]
    ring
  rw [he] at h
  change (1 ≤ n ∧ (⌊arg n⌋ : ℤ) - 2 - ⌊branchImag n / (2*π*log 2) + 1/2⌋ = 1) ↔ _
  rw [h]
  exact and_iff_right hn

lemma data_of_term {n : ℕ} (hn : Term n) :
    0 < n ∧ ∃ v, shift n < v ∧ v < shift n+π/2 ∧ scalar v = log 2/2 ∧ phase n < width n v := by
  have hp : 0 < n := hn.1
  obtain ⟨hlo, hhi, he⟩ := branch_spec hp
  exact ⟨hp, branchImag n, hlo, hhi, he, (qual_iff hp).1 hn⟩

lemma term_of_small {n : ℕ} (hn : 0 < n) (hp : phase n < c) : Term n :=
  (qual_iff hn).2 (hp.trans (width_lo (branch_spec hn).2.1))

lemma arg_bounds (n : ℕ) : ((n:ℝ)+2)*1.442695 < arg n ∧ arg n < ((n:ℝ)+2)*1.442696 := by
  have hp : 0 < (n:ℝ)+2 := by positivity
  exact ⟨by simpa only [mul_one_div] using mul_lt_mul_of_pos_left recip.1 hp,
    by simpa only [mul_one_div] using mul_lt_mul_of_pos_left recip.2 hp⟩

lemma phase_cert (n : ℕ) (B : ℤ) (h : phase n < (B:ℝ)/1000000) :
    1442695*((n:ℤ)+2) < 1000000*⌊arg n⌋+B ∧ 1000000*⌊arg n⌋ < 1442696*((n:ℤ)+2) := by
  obtain ⟨hlo, hhi⟩ := arg_bounds n
  have hf := Int.floor_le (arg n)
  unfold phase Int.fract at h
  constructor
  · exact_mod_cast (show 1442695*((n:ℝ)+2) < 1000000*(⌊arg n⌋:ℝ)+(B:ℝ) by linarith)
  · exact_mod_cast (show 1000000*(⌊arg n⌋:ℝ) < 1442696*((n:ℝ)+2) by linarith)

lemma no_initial {n : ℕ} (hterm : Term n) : 50 ≤ n := by
  obtain ⟨hn, v, hlo, hhi, he, hp⟩ := data_of_term hterm
  by_contra! h50
  have hc : ∀ (N : ℕ) (d b : ℝ), N ≤ n → 0 < d → 1 ≤ (6*(N:ℝ))*d →
      3*(6*(N:ℝ))*(1+d) < ∑ k ∈ Finset.range 8, ((6*(N:ℝ))*d) ^ k / (Nat.factorial k : ℝ) →
      (1/40:ℝ)+(7/30)*d ≤ b → phase n < b :=
    fun N d b hN hd ht hs hb => hp.trans (width_cut hN hlo hhi he hd ht hs hb)
  have h1 : n ≠ 1 := by
    intro h
    have := phase_cert n 166667 (hc 1 (3/5) _ (by omega) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num))
    subst n
    norm_num at this
    omega
  have hcases : n = 5 ∨ n = 14 ∨ n = 23 ∨ n = 32 ∨ n = 41 := by
    have hh := phase_cert n 125000 (hc 2 (2/5) _ (by omega) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num))
    interval_cases n <;> norm_num at hh ⊢ <;> omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · have hh := phase_cert 5 90000 (hc 5 (1/4) _ (by omega) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num))
    norm_num at hh
    omega
  · have hh := phase_cert 14 80000 (hc 14 (1/8) _ (by omega) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num))
    norm_num at hh
    omega
  · have hh := phase_cert 23 60000 (hc 14 (1/8) _ (by omega) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num))
    norm_num at hh
    omega
  · have hh := phase_cert 32 50000 (hc 32 (1/10) _ (by omega) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num))
    norm_num at hh
    omega
  · have hh := phase_cert 41 35000 (hc 41 (1/25) _ (by omega) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num))
    norm_num at hh
    omega

lemma phase_upper {n : ℕ} (hn : Term n) : phase n < 31/1000 := by
  obtain ⟨_, v, hlo, hhi, he, hp⟩ := data_of_term hn
  refine hp.trans (width_cut (no_initial hn) hlo hhi he (d := 1/40) ?_ ?_ ?_ ?_) <;>
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma phase_shift {n d : ℕ} {k : ℤ} {x : ℝ} (h : (d:ℝ)/log 2 = (k:ℝ)+x) :
    phase (n+d) = Int.fract (phase n+x) := by
  unfold phase
  apply Int.fract_eq_fract.mpr
  refine ⟨k + ⌊arg n⌋, ?_⟩
  have hd : arg (n+d) = arg n + (d:ℝ)/log 2 := by
    dsimp only [arg]
    rw [Nat.cast_add]
    ring
  rw [hd, h, Int.cast_add]
  unfold Int.fract
  ring

lemma phase_return {n : ℕ} (hn : Term n) : Term (n+9) ∨ Term (n+61) := by
  obtain ⟨ha, hab, hbc, hB, _⟩ := constants
  have hup := phase_upper hn
  have hnon : 0 ≤ phase n := Int.fract_nonneg (arg n)
  have hf (x : ℝ) (hx : 0 ≤ x) : Int.fract x ≤ x := by
    have hh : (0:ℝ) ≤ (⌊x⌋:ℝ) := by exact_mod_cast (Int.floor_nonneg.mpr hx)
    unfold Int.fract
    linarith
  by_cases hh : alpha ≤ phase n
  · left
    apply term_of_small (by omega)
    rw [phase_shift (k := 13) (x := -alpha) (by norm_num [alpha])]
    exact (hf _ (by linarith)).trans_lt (by linarith)
  · right
    apply term_of_small (by omega)
    rw [phase_shift (k := 88) (x := beta-alpha) (by norm_num [alpha,beta]; ring)]
    exact (hf _ (by linarith)).trans_lt (by linarith)

lemma residue (d : ℕ) (k : ℤ) (hd : 1 ≤ d) (hd' : d ≤ 61)
    (hh : |(d:ℝ)/log 2 - (k:ℝ)| < 31/1000) : d = 9 ∨ d = 52 ∨ d = 61 := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hlo := mul_lt_mul_of_pos_left recip.1 dp
  have hhi := mul_lt_mul_of_pos_left recip.2 dp
  simp only [mul_one_div] at hlo hhi
  obtain ⟨hl, hu⟩ := abs_lt.mp hh
  have hzi : 1442695*(d:ℤ) < 1000000*k+31000 := by
    exact_mod_cast (show 1442695*(d:ℝ) < 1000000*(k:ℝ)+31000 by linarith)
  have hzj : 1000000*k < 1442696*(d:ℤ)+31000 := by
    exact_mod_cast (show 1000000*(k:ℝ) < 1442696*(d:ℝ)+31000 by linarith)
  interval_cases d <;> norm_num at hzi hzj ⊢ <;> omega

lemma shift_diff {m n : ℕ} (hmn : m ≤ n) :
    ((n-m:ℕ):ℝ)/log 2 - ((⌊arg n⌋ - ⌊arg m⌋ : ℤ) : ℝ) = phase n - phase m := by
  rw [Nat.cast_sub hmn, Int.cast_sub]
  unfold phase Int.fract
  simp only [arg]
  ring

lemma gaps {m n : ℕ} (hmn : m < n) (hm : Term m) (hn : Term n)
    (ha : ∀ j, m < j → j < n → ¬ Term j) : n-m = 9 ∨ n-m = 52 ∨ n-m = 61 := by
  have hbound : n ≤ m+61 := by
    by_contra! hh
    rcases phase_return hm with h | h
    · exact ha (m+9) (by omega) (by omega) h
    · exact ha (m+61) (by omega) (by omega) h
  apply residue (n-m) (⌊arg n⌋ - ⌊arg m⌋) (by omega) (by omega)
  rw [shift_diff hmn.le, abs_lt]
  have hm0 : 0 ≤ phase m := Int.fract_nonneg _
  have hn0 : 0 ≤ phase n := Int.fract_nonneg _
  constructor <;> linarith [phase_upper hm, phase_upper hn]

lemma term_fifty : Term 50 := by
  apply term_of_small (by norm_num)
  obtain ⟨hl, hu⟩ := arg_bounds 50
  have hf : ⌊arg 50⌋ = (75 : ℤ) := Int.floor_eq_iff.mpr ⟨by norm_num at hl ⊢; linarith, by norm_num at hu ⊢; linarith⟩
  have he : phase 50 = beta := by
    unfold phase Int.fract
    rw [hf]
    norm_num [arg, beta]
  rw [he]
  exact constants.2.2.1

lemma infinite_terms : (Set.ofPred Term).Infinite := by
  intro hfin
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image (Set.ofPred Term) id hfin ⟨50, term_fifty⟩
  rcases phase_return hm with h | h
  · have hh := hmax (m+9) h
    dsimp at hh
    omega
  · have hh := hmax (m+61) h
    dsimp at hh
    omega

end A172470Proof

open A172470Proof OMA.S_oeis_a172470

theorem OMA.solution : type_of% @OMA.S_oeis_a172470.main := by
  intro n hn
  let k := n-1
  have he : n+1-1 = k+1 := by dsimp [k]; omega
  simp only [a172468, he]
  apply gaps ((Nat.nth_lt_nth infinite_terms).2 (by omega : k < k+1))
    (Nat.nth_mem_of_infinite infinite_terms k) (Nat.nth_mem_of_infinite infinite_terms (k+1))
  intro j hj hj' hterm
  exact (not_le_of_gt hj) (Nat.le_nth_of_lt_nth_succ hj' hterm)
