import OMAStatements.S_mo_396492

/- The crux is strip pole cancellation. For every t : ℝ with 0 < t and every
Q : Fin 3 → ℂ → ℂ, suppose for all j : Fin 3 and all w : ℂ that Q j is
meromorphic at w, Q j (w + 1) = Q j w, and Q j is analytic at w whenever
w.im = 0 or w.im = t. Then there exist B : ℂ → ℂ and F : Fin 3 → ℂ → ℂ
analytic and bounded on the open unit disk and analytic at each point of
the unit circle other than ±1, such that z ↦ z * B(z)^2 is an infinite
Blaschke product there, |B(z)| = 1 and F j z = B z * Q j (psi t z) for
all j and all boundary points other than ±1, and for each z in the open
disk, on some punctured neighborhood of z, B is nonzero and
F j = B * (Q j ∘ psi t) for every j. -/

open Filter Set
open scoped Topology BigOperators

noncomputable section

private def rho : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩

private theorem rho_im_pos : 0 < rho.im := by
  change 0 < Real.sqrt 3 / 2
  positivity

private theorem rho_quad : rho ^ 2 + rho + 1 = 0 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;>
    simp [rho, pow_two, Complex.mul_re, Complex.mul_im] <;>
    nlinarith

private theorem rho_cube : rho ^ 3 = 1 := by
  linear_combination (rho - 1) * rho_quad

private theorem rho_ne : rho ≠ 0 := by
  intro h
  simpa [h] using rho_cube

private theorem conj_rho : star rho = -1 - rho := by
  apply Complex.ext <;> norm_num [rho, Complex.star_def]

private def hex : PeriodPair where
  ω₁ := 1
  ω₂ := rho
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    have hb := congrArg Complex.im h
    simp [Complex.smul_re, Complex.smul_im] at hb
    have hb0 : b = 0 := hb.resolve_right rho_im_pos.ne'
    simp [hb0] at h
    simpa using And.intro h hb0

private theorem rho_mem : rho ∈ hex.lattice := hex.ω₂_mem_lattice

private theorem one_mem : (1 : ℂ) ∈ hex.lattice := hex.ω₁_mem_lattice

private theorem rho_mul_mem (z : hex.lattice) : rho * (z : ℂ) ∈ hex.lattice := by
  obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp z.property
  change (m : ℂ) * 1 + n * rho = (z : ℂ) at h
  have hr : rho ^ 2 = -1 - rho := by linear_combination rho_quad
  apply PeriodPair.mem_lattice.mpr
  refine ⟨-n, m-n, ?_⟩
  change ((-n : ℤ) : ℂ) * 1 + ((m-n : ℤ) : ℂ) * rho = rho * (z : ℂ)
  push_cast
  rw [← h]
  linear_combination -(n : ℂ) * hr

private def rot : hex.lattice ≃ hex.lattice where
  toFun z := ⟨rho * (z : ℂ), rho_mul_mem z⟩
  invFun z := ⟨rho * (rho * (z : ℂ)), rho_mul_mem ⟨_, rho_mul_mem z⟩⟩
  left_inv z := by
    apply Subtype.ext
    change rho * (rho * (rho * (z : ℂ))) = z
    calc
      _ = rho ^ 3 * (z : ℂ) := by ring
      _ = _ := by rw [rho_cube, one_mul]
  right_inv z := by
    apply Subtype.ext
    change rho * (rho * (rho * (z : ℂ))) = z
    calc
      _ = rho ^ 3 * (z : ℂ) := by ring
      _ = _ := by rw [rho_cube, one_mul]

private theorem conj_mem (z : hex.lattice) : star (z : ℂ) ∈ hex.lattice := by
  obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp z.property
  change (m : ℂ) * 1 + n * rho = (z : ℂ) at h
  apply PeriodPair.mem_lattice.mpr
  refine ⟨m-n, -n, ?_⟩
  change ((m-n : ℤ) : ℂ) * 1 + ((-n : ℤ) : ℂ) * rho = star (z : ℂ)
  rw [← h]
  push_cast
  simp only [star_add, star_mul, star_one, star_intCast, conj_rho]
  ring

private def conjLat : hex.lattice ≃ hex.lattice where
  toFun z := ⟨star (z : ℂ), conj_mem z⟩
  invFun z := ⟨star (z : ℂ), conj_mem z⟩
  left_inv z := Subtype.ext (star_star _)
  right_inv z := Subtype.ext (star_star _)

private theorem wp_conj (z : ℂ) :
    hex.weierstrassP (star z) = star (hex.weierstrassP z) := by
  simp only [PeriodPair.weierstrassP, Complex.star_def, Complex.conj_tsum]
  rw [← conjLat.tsum_eq]
  congr 1
  ext l
  change 1 / (star z - star (l : ℂ)) ^ 2 - 1 / (star (l : ℂ)) ^ 2 =
    star (1 / (z - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2)
  simp only [star_sub, star_div₀, star_one, star_pow]

private theorem wd_conj (z : ℂ) :
    hex.derivWeierstrassP (star z) = star (hex.derivWeierstrassP z) := by
  simp only [PeriodPair.derivWeierstrassP, Complex.star_def, map_neg, Complex.conj_tsum]
  congr 1
  rw [← conjLat.tsum_eq]
  congr 1
  ext l
  change 2 / (star z - star (l : ℂ)) ^ 3 = star (2 / (z - (l : ℂ)) ^ 3)
  simp only [star_sub, star_div₀, star_ofNat, star_pow]

private theorem wp_rotate (z : ℂ) :
    hex.weierstrassP (rho * z) = (rho ^ 2)⁻¹ * hex.weierstrassP z := by
  unfold PeriodPair.weierstrassP
  rw [← tsum_mul_left, ← rot.tsum_eq]
  congr 1
  ext l
  change 1 / (rho * z - rho * (l : ℂ)) ^ 2 - 1 / (rho * (l : ℂ)) ^ 2 =
    (rho ^ 2)⁻¹ * (1 / (z - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [show rho * z - rho * (l : ℂ) = rho * (z - (l : ℂ)) by ring]
  rw [mul_pow, mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul, mul_sub]
  ac_rfl

private theorem wd_rotate (z : ℂ) :
    hex.derivWeierstrassP (rho * z) = hex.derivWeierstrassP z := by
  unfold PeriodPair.derivWeierstrassP
  congr 1
  rw [← rot.tsum_eq]
  congr 1
  ext l
  change 2 / (rho * z - rho * (l : ℂ)) ^ 3 = 2 / (z - (l : ℂ)) ^ 3
  rw [← mul_sub, mul_pow, rho_cube, one_mul]

private theorem g₂_zero : hex.g₂ = 0 := by
  suffices hg : hex.G 4 = 0 by simp [PeriodPair.g₂, hg]
  have h : hex.G 4 = (rho ^ 4)⁻¹ * hex.G 4 := by
    unfold PeriodPair.G
    rw [← tsum_mul_left, ← rot.tsum_eq]
    congr 1
    ext l
    change ((rho * (l : ℂ)) ^ 4)⁻¹ = (rho ^ 4)⁻¹ * ((l : ℂ) ^ 4)⁻¹
    rw [mul_pow, mul_inv_rev, mul_comm]
  have hn : (rho ^ 4)⁻¹ ≠ 1 := by
    rw [pow_succ, rho_cube, one_mul]
    intro hh
    have hh : rho = 1 := by simpa using congrArg Inv.inv hh
    have hi := congrArg Complex.im hh
    simp at hi
    exact rho_im_pos.ne' hi
  exact (mul_eq_zero.mp (show (1-(rho^4)⁻¹) * hex.G 4 = 0 by
    linear_combination h)).resolve_left (sub_ne_zero.mpr (Ne.symm hn))

private def special : ℂ := (1 - rho) / 3

private theorem special_not_mem : special ∉ hex.lattice := by
  intro hm
  obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp hm
  change (m : ℂ) * 1 + (n : ℂ) * rho = (1-rho)/3 at h
  have hi := congrArg Complex.im h
  have hs : ((1-rho)/3 : ℂ).im = -rho.im / 3 := by
    simp [Complex.div_im, Complex.normSq]
  rw [hs] at hi
  simp only [mul_one, Complex.add_im, Complex.intCast_im, Complex.mul_im,
    Complex.intCast_re, zero_mul, add_zero, zero_add] at hi
  have hn : (3 * (n : ℝ) + 1) * rho.im = 0 := by linear_combination 3 * hi
  have hw : (3 * (n : ℝ) + 1) = 0 := (mul_eq_zero.mp hn).resolve_right rho_im_pos.ne'
  have hz : 3 * n + 1 = 0 := by exact_mod_cast hw
  omega

private theorem wp_special : hex.weierstrassP special = 0 := by
  have hrot : rho * special = special + rho := by
    unfold special
    linear_combination -(1/3 : ℂ) * rho_quad
  have h := wp_rotate special
  rw [hrot, hex.weierstrassP_add_coe special ⟨rho, rho_mem⟩] at h
  have hn : (rho ^ 2)⁻¹ ≠ 1 := by
    intro ht
    have ht : rho ^ 2 = 1 := by simpa using congrArg Inv.inv ht
    have hr : rho = -2 := by linear_combination rho_quad - ht
    have hi := congrArg Complex.im hr
    norm_num at hi
    exact rho_im_pos.ne' hi
  exact (mul_eq_zero.mp (show (1-(rho^2)⁻¹) * hex.weierstrassP special = 0 by
    linear_combination h)).resolve_left (sub_ne_zero.mpr (Ne.symm hn))

private theorem wd_special_imag : star (hex.derivWeierstrassP special) =
    -hex.derivWeierstrassP special := by
  rw [← wd_conj]
  have h : star special = -(rho * (rho * special)) := by
    unfold special
    simp only [star_div₀, star_sub, star_one, star_ofNat, conj_rho]
    linear_combination (rho_quad - rho_cube) / 3
  rw [h, hex.derivWeierstrassP_neg, wd_rotate, wd_rotate]

private theorem wd_special_ne : hex.derivWeierstrassP special ≠ 0 := by
  intro h
  have hg : hex.g₃ = 0 := by
    simpa [h, wp_special, g₂_zero] using
      (hex.derivWeierstrassP_sq special special_not_mem).symm
  have ha := hex.analyticOnNhd_weierstrassP special special_not_mem
  have hfin : meromorphicOrderAt hex.weierstrassP special ≠ ⊤ := by
    apply (show MeromorphicOn hex.weierstrassP univ from
      fun z _ ↦ hex.meromorphic_weierstrassP z).meromorphicOrderAt_ne_top_of_isPreconnected
        (x := 0) isPreconnected_univ (mem_univ _) (mem_univ _)
    rw [hex.order_weierstrassP 0 (zero_mem _)]
    norm_num
  have hn : analyticOrderAt hex.weierstrassP special ≠ ⊤ := by
    intro ht
    exact hfin (by simp [ha.meromorphicOrderAt_eq, ht])
  lift analyticOrderAt hex.weierstrassP special to ℕ using hn with n hₙ
  have hn0 : n ≠ 0 := by
    intro hz
    exact (ha.analyticOrderAt_ne_zero.mpr wp_special) (by simpa [hz] using hₙ.symm)
  have hp : meromorphicOrderAt hex.weierstrassP special = (↑(n : ℤ) : WithTop ℤ) := by
    simp [ha.meromorphicOrderAt_eq, ← hₙ]
  have hd : meromorphicOrderAt hex.derivWeierstrassP special = (↑((n : ℤ) - 1) : WithTop ℤ) := by
    rw [← hex.deriv_weierstrassP]
    exact meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast hn0) hp
  have hr : (hex.derivWeierstrassP ^ 2) =ᶠ[𝓝[≠] special]
      (fun z ↦ (4 : ℂ)) * hex.weierstrassP ^ 3 := by
    filter_upwards [show ∀ᶠ z in 𝓝[≠] special, z ∈ (↑hex.lattice : Set ℂ)ᶜ from
      (show ∀ᶠ z in 𝓝 special, z ∈ (↑hex.lattice : Set ℂ)ᶜ from
        hex.isClosed_lattice.isOpen_compl.mem_nhds special_not_mem).filter_mono nhdsWithin_le_nhds] with z hz
    simpa [g₂_zero, hg] using hex.derivWeierstrassP_sq z hz
  have ho := meromorphicOrderAt_congr hr
  have h4 : AnalyticAt ℂ (fun _ : ℂ ↦ (4 : ℂ)) special := analyticAt_const
  rw [meromorphicOrderAt_pow (hex.meromorphic_derivWeierstrassP special),
    meromorphicOrderAt_mul_of_ne_zero h4 (by norm_num),
    meromorphicOrderAt_pow (hex.meromorphic_weierstrassP special), hd, hp] at ho
  have he : (2 : ℤ) * ((n : ℤ) - 1) = 3 * (n : ℤ) := by
    change (↑(2 : ℤ) : WithTop ℤ) * ↑((n : ℤ) - 1) = ↑(3 : ℤ) * ↑(n : ℤ) at ho
    rwa [← WithTop.coe_mul, ← WithTop.coe_mul, WithTop.coe_eq_coe] at ho
  omega

private def shift : ℂ := ((Real.sqrt 3 * |(hex.derivWeierstrassP special).im| : ℝ) : ℂ)

private theorem shift_pos : 0 < shift.re := by
  have hre : (hex.derivWeierstrassP special).re = 0 := by
    have h := congrArg Complex.re wd_special_imag
    simp [Complex.star_def] at h
    linarith
  have him : (hex.derivWeierstrassP special).im ≠ 0 := by
    intro hi
    exact wd_special_ne (Complex.ext (by simpa using hre) (by simpa using hi))
  exact mul_pos (Real.sqrt_pos.2 (by norm_num)) (abs_pos.mpr him)

private theorem shift_sq : shift ^ 2 = 3 * hex.g₃ := by
  have hre : (hex.derivWeierstrassP special).re = 0 := by
    have h := congrArg Complex.re wd_special_imag
    simp [Complex.star_def] at h
    linarith
  have hd := hex.derivWeierstrassP_sq special special_not_mem
  rw [wp_special, g₂_zero] at hd
  have hI : hex.derivWeierstrassP special =
      ((hex.derivWeierstrassP special).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hre]
  rw [hI] at hd
  simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, sub_zero, zero_sub, mul_pow,
    Complex.I_sq, mul_neg, mul_one, neg_inj] at hd
  unfold shift
  push_cast
  rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  have hh : |(hex.derivWeierstrassP special).im| ^ 2 =
      (hex.derivWeierstrassP special).im ^ 2 := sq_abs _
  rw [← Complex.ofReal_pow, hh, Complex.ofReal_pow, hd]
  norm_num

private theorem shift_ne : shift ≠ 0 := by
  intro h
  simpa [h] using shift_pos

private def multiplier : ℂ :=
  (-((24 * shift.re) ^ (1 / 3 : ℝ)) : ℝ)

private theorem multiplier_cube : multiplier ^ 3 = -(24 * shift) := by
  have h : (0 : ℝ) ≤ 24 * shift.re := mul_nonneg (by norm_num) shift_pos.le
  have he : ((24 * shift.re) ^ (1 / 3 : ℝ)) ^ 3 = 24 * shift.re := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h]
    norm_num
  unfold multiplier
  rw [← Complex.ofReal_pow, neg_pow, he]
  push_cast
  rw [show ((shift.re : ℝ) : ℂ) = shift from rfl]
  ring

private def denominator (w : ℂ) : ℂ := 1 + hex.derivWeierstrassP w ^ 2

private def numerator (j : Fin 3) (w : ℂ) : ℂ :=
  ![hex.derivWeierstrassP w + shift, multiplier * hex.weierstrassP w,
    hex.derivWeierstrassP w - shift] j

private def stripTriple (j : Fin 3) (w : ℂ) : ℂ := by
  classical
  exact if w ∈ hex.lattice then 0 else numerator j w / denominator w

private theorem denominator_meromorphic : Meromorphic denominator := by
  intro w
  exact (analyticAt_const (v := (1 : ℂ))).meromorphicAt.add
    ((hex.meromorphic_derivWeierstrassP w).pow 2)

private theorem numerator_meromorphic (j : Fin 3) : Meromorphic (numerator j) := by
  intro w
  fin_cases j
  · exact (hex.meromorphic_derivWeierstrassP w).add analyticAt_const.meromorphicAt
  · exact analyticAt_const.meromorphicAt.mul (hex.meromorphic_weierstrassP w)
  · exact (hex.meromorphic_derivWeierstrassP w).sub analyticAt_const.meromorphicAt

private theorem stripTriple_equiv (j : Fin 3) (w : ℂ) :
    stripTriple j =ᶠ[𝓝[≠] w] (fun z ↦ numerator j z / denominator z) := by
  have he : ∀ᶠ z : ℂ in 𝓝 w, z ∈ ((↑hex.lattice : Set ℂ) \ {w})ᶜ :=
    hex.compl_lattice_sdiff_singleton_mem_nhds w
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzw
  have hl : z ∉ hex.lattice := fun h ↦ hz ⟨h, hzw⟩
  simp [stripTriple, hl]

private theorem stripTriple_meromorphic (j : Fin 3) : Meromorphic (stripTriple j) :=
  fun w ↦ ((numerator_meromorphic j w).div (denominator_meromorphic w)).congr
    (stripTriple_equiv j w).symm

private theorem wp_order (w : ℂ) (hw : w ∈ hex.lattice) :
    meromorphicOrderAt hex.derivWeierstrassP w = -3 := by
  rw [← hex.deriv_weierstrassP]
  exact meromorphicOrderAt_deriv_eq_sub_one (n := -2) (show ((-2 : ℤ) : ℂ) ≠ 0 by norm_num)
    (by simpa using hex.order_weierstrassP w hw)

private theorem denominator_order (w : ℂ) (hw : w ∈ hex.lattice) :
    meromorphicOrderAt denominator w = -6 := by
  change meromorphicOrderAt ((fun _ : ℂ ↦ (1 : ℂ)) + hex.derivWeierstrassP ^ 2) w = _
  have ho : meromorphicOrderAt (hex.derivWeierstrassP ^ 2) w = -6 := by
    rw [meromorphicOrderAt_pow (hex.meromorphic_derivWeierstrassP w), wp_order w hw]
    decide
  rw [meromorphicOrderAt_add_eq_right_of_lt analyticAt_const.meromorphicAt, ho]
  rw [ho, meromorphicOrderAt_const, if_neg one_ne_zero]
  decide

private theorem stripTriple_analytic_lattice (j : Fin 3) (w : ℂ)
    (hw : w ∈ hex.lattice) : AnalyticAt ℂ (stripTriple j) w := by
  apply AnalyticAt.of_meromorphicOrderAt_pos _ (by simp [stripTriple, hw])
  rw [meromorphicOrderAt_congr (stripTriple_equiv j w)]
  change 0 < meromorphicOrderAt (numerator j / denominator) w
  rw [meromorphicOrderAt_div (numerator_meromorphic j w) (denominator_meromorphic w),
    denominator_order w hw]
  fin_cases j
  · change 0 < meromorphicOrderAt (hex.derivWeierstrassP + fun _ ↦ shift) w - _
    rw [meromorphicOrderAt_add_eq_left_of_lt analyticAt_const.meromorphicAt, wp_order w hw]
    · decide
    · rw [wp_order w hw, meromorphicOrderAt_const, if_neg shift_ne]
      decide
  · change 0 < meromorphicOrderAt ((fun _ ↦ multiplier) * hex.weierstrassP) w - _
    have hm : multiplier ≠ 0 := by
      intro he
      have hh := multiplier_cube
      simp [he, shift_ne] at hh
    rw [meromorphicOrderAt_mul_of_ne_zero analyticAt_const hm, hex.order_weierstrassP w hw]
    decide
  · change 0 < meromorphicOrderAt (hex.derivWeierstrassP + fun _ ↦ -shift) w - _
    rw [meromorphicOrderAt_add_eq_left_of_lt analyticAt_const.meromorphicAt, wp_order w hw]
    · decide
    · rw [wp_order w hw, meromorphicOrderAt_const, if_neg (neg_ne_zero.mpr shift_ne)]
      decide

private theorem stripTriple_cubic (w : ℂ) :
    stripTriple 0 w ^ 3 + stripTriple 1 w ^ 3 = stripTriple 2 w ^ 3 := by
  by_cases hw : w ∈ hex.lattice
  · simp [stripTriple, hw]
  have he := hex.derivWeierstrassP_sq w hw
  rw [g₂_zero, zero_mul, sub_zero] at he
  simp only [stripTriple, if_neg hw]
  change ((hex.derivWeierstrassP w + shift) / denominator w) ^ 3 +
    ((multiplier * hex.weierstrassP w) / denominator w) ^ 3 =
    ((hex.derivWeierstrassP w - shift) / denominator w) ^ 3
  simp only [div_pow, mul_pow, multiplier_cube]
  rw [← add_div]
  congr 1
  linear_combination 6 * shift * he + 2 * shift * shift_sq

private theorem stripTriple_periodic (j : Fin 3) (l : hex.lattice) :
    Function.Periodic (stripTriple j) l := by
  intro w
  have hl : w + (l : ℂ) ∈ hex.lattice ↔ w ∈ hex.lattice := by
    constructor
    · intro h
      simpa using sub_mem h l.property
    · exact fun h ↦ add_mem h l.property
  by_cases h : w ∈ hex.lattice
  · simp [stripTriple, h, hl.mpr h]
  · have h' := mt hl.mp h
    fin_cases j <;> simp [stripTriple, h, h', numerator, denominator, hex.weierstrassP_add_coe,
      hex.derivWeierstrassP_add_coe]

private theorem stripTriple_conj (j : Fin 3) (w : ℂ) :
    stripTriple j (star w) = star (stripTriple j w) := by
  have hl : star w ∈ hex.lattice ↔ w ∈ hex.lattice :=
    ⟨fun h ↦ by simpa using conj_mem ⟨_, h⟩, fun h ↦ conj_mem ⟨_, h⟩⟩
  have hs : star shift = shift := by simp [shift]
  have hm : star multiplier = multiplier := by simp [multiplier]
  by_cases h : w ∈ hex.lattice
  · simp only [stripTriple, if_pos h, if_pos (hl.mpr h), star_zero]
  · simp only [stripTriple, if_neg h, if_neg (mt hl.mp h), star_div₀]
    congr 1
    · fin_cases j
      · change hex.derivWeierstrassP (star w) + shift = star (hex.derivWeierstrassP w + shift)
        rw [wd_conj, star_add, hs]
      · change multiplier * hex.weierstrassP (star w) = star (multiplier * hex.weierstrassP w)
        rw [wp_conj, star_mul, hm, mul_comm]
      · change hex.derivWeierstrassP (star w) - shift = star (hex.derivWeierstrassP w - shift)
        rw [wd_conj, star_sub, hs]
    · simp only [denominator, wd_conj, star_add, star_pow, star_one]

private def edge (t : ℝ) : Set ℂ := {w | w.im = 0 ∨ w.im = t}

private theorem star_eq_if_im_zero {w : ℂ} (h : w.im = 0) : star w = w := by
  apply Complex.ext <;> simp [Complex.star_def, h]

private theorem stripTriple_edge (j : Fin 3) {w : ℂ} (hw : w ∈ edge rho.im) :
    AnalyticAt ℂ (stripTriple j) w ∧ star (stripTriple j w) = stripTriple j w := by
  have hreal : star (hex.derivWeierstrassP w) = hex.derivWeierstrassP w := by
    rcases hw with h | h
    · rw [← wd_conj, star_eq_if_im_zero h]
    · have h0 : (w-rho).im = 0 := by simp [h]
      have hp : hex.derivWeierstrassP (w-rho) = hex.derivWeierstrassP w :=
        hex.derivWeierstrassP_sub_coe w ⟨rho, rho_mem⟩
      rw [← hp, ← wd_conj, star_eq_if_im_zero h0]
  refine ⟨?_, ?_⟩
  · by_cases hl : w ∈ hex.lattice
    · exact stripTriple_analytic_lattice j w hl
    · have hp := hex.analyticOnNhd_weierstrassP w hl
      have hd := hex.analyticOnNhd_derivWeierstrassP w hl
      have hne : denominator w ≠ 0 := by
        have hd0 : (hex.derivWeierstrassP w).im = 0 := by
          have hi := congrArg Complex.im hreal
          simp [Complex.star_def] at hi
          linarith
        intro he
        have hr := congrArg Complex.re he
        simp [denominator, pow_two, Complex.mul_re, hd0] at hr
        nlinarith [sq_nonneg (hex.derivWeierstrassP w).re]
      have hn : AnalyticAt ℂ (numerator j) w := by
        fin_cases j
        · exact hd.add analyticAt_const
        · exact analyticAt_const.mul hp
        · exact hd.sub analyticAt_const
      have hh : AnalyticAt ℂ denominator w := analyticAt_const.add (hd.pow 2)
      apply (hn.div hh hne).congr
      have he : ∀ᶠ z in 𝓝 w, z ∈ (↑hex.lattice : Set ℂ)ᶜ :=
        hex.isClosed_lattice.isOpen_compl.mem_nhds hl
      filter_upwards [he] with z hz
      exact (if_neg hz).symm
  · rcases hw with h | h
    · rw [← stripTriple_conj, star_eq_if_im_zero h]
    · have h0 : (w-rho).im = 0 := by simp [h]
      have hp : stripTriple j (w-rho) = stripTriple j w :=
        (stripTriple_periodic j ⟨rho, rho_mem⟩).sub_eq w
      rw [← hp, ← stripTriple_conj, star_eq_if_im_zero h0]

private theorem stripTriple_independent {U : Set ℂ} (hU : IsOpen U) (hn : U.Nonempty)
    (s t : ℂ) (he : ∀ w ∈ U, s * stripTriple 0 w + t * stripTriple 2 w = 0) :
    s = 0 ∧ t = 0 := by
  obtain ⟨w, hw⟩ := hn
  have hdtop : meromorphicOrderAt denominator w ≠ ⊤ := by
    apply (show MeromorphicOn denominator univ from
      fun x _ ↦ denominator_meromorphic x).meromorphicOrderAt_ne_top_of_isPreconnected
        (x := 0) isPreconnected_univ (mem_univ _) (mem_univ _)
    rw [denominator_order _ (zero_mem _)]
    decide
  have hden := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
    (denominator_meromorphic w)).mp hdtop
  have hl : ∀ᶠ z : ℂ in 𝓝 w, z ∈ ((↑hex.lattice : Set ℂ) \ {w})ᶜ :=
    hex.compl_lattice_sdiff_singleton_mem_nhds w
  have hu : ∀ᶠ z in 𝓝 w, z ∈ U := hU.mem_nhds hw
  have hlin : ∀ᶠ z in 𝓝[≠] w,
      (s + t) * hex.derivWeierstrassP z + (s - t) * shift = 0 := by
    filter_upwards [hden, hl.filter_mono nhdsWithin_le_nhds,
      hu.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hdz hlz huz hzw
    have ht : z ∉ hex.lattice := fun h ↦ hlz ⟨h, hzw⟩
    have hz := he z huz
    simp only [stripTriple, if_neg ht] at hz
    change s * ((hex.derivWeierstrassP z + shift) / denominator z) +
      t * ((hex.derivWeierstrassP z - shift) / denominator z) = 0 at hz
    field_simp at hz
    linear_combination hz
  have hst : s + t = 0 := by
    by_contra hne
    let R : ℂ → ℂ := (fun _ ↦ s + t) * hex.derivWeierstrassP + (fun _ ↦ (s - t) * shift)
    have hm : MeromorphicOn R univ := fun x _ ↦
      (analyticAt_const.meromorphicAt.mul (hex.meromorphic_derivWeierstrassP x)).add
        analyticAt_const.meromorphicAt
    have ho : meromorphicOrderAt R 0 = -3 := by
      have hh : meromorphicOrderAt ((fun _ : ℂ ↦ s + t) * hex.derivWeierstrassP) 0 = -3 := by
        rw [meromorphicOrderAt_mul_of_ne_zero analyticAt_const hne, wp_order _ (zero_mem _)]
      unfold R
      rw [meromorphicOrderAt_add_eq_left_of_lt analyticAt_const.meromorphicAt, hh]
      rw [hh, meromorphicOrderAt_const]
      split <;> decide
    have hfin := hm.meromorphicOrderAt_ne_top_of_isPreconnected
      (x := 0) (y := w) isPreconnected_univ (mem_univ _) (mem_univ _) (by rw [ho]; decide)
    exact hfin (meromorphicOrderAt_eq_top_iff.mpr hlin)
  have hdiff : s - t = 0 := by
    have hconst : (s - t) * shift = 0 := by
      have hh : ∀ᶠ _ : ℂ in 𝓝[≠] w, (s - t) * shift = 0 := by simpa [hst] using hlin
      obtain ⟨_, h⟩ := hh.exists
      exact h
    exact (mul_eq_zero.mp hconst).resolve_right shift_ne
  exact ⟨by linear_combination (hst + hdiff) / 2, by linear_combination (hst - hdiff) / 2⟩

private def strip (t : ℝ) : Set ℂ := {w | 0 < w.im ∧ w.im < t}
private def closedStrip (t : ℝ) : Set ℂ := {w | 0 ≤ w.im ∧ w.im ≤ t}
private def boundary (z : ℂ) : Prop := ‖z‖ = 1 ∧ z ≠ 1 ∧ z ≠ -1
private def cay (z : ℂ) : ℂ := (1+z)/(1-z)
private def uncay (z : ℂ) : ℂ := (z-1)/(z+1)
private def psi (t : ℝ) (z : ℂ) : ℂ :=
  ((t / Real.pi : ℝ) : ℂ) * Complex.log (cay z) + ((t / 2 : ℝ) : ℂ) * Complex.I
private def sig (t : ℝ) (w : ℂ) : ℂ :=
  ((Real.pi / t : ℝ) : ℂ) * (w - ((t / 2 : ℝ) : ℂ) * Complex.I)
private def phi (t : ℝ) (w : ℂ) : ℂ := uncay (Complex.exp (sig t w))

private theorem cay_re (z : ℂ) :
    (cay z).re = (1 - ‖z‖ ^ 2) / Complex.normSq (1-z) := by
  rw [← Complex.normSq_eq_norm_sq]
  unfold cay
  rw [Complex.div_re]
  congr 1
  simp [Complex.normSq, Complex.mul_re]
  ring

private theorem cay_ne_zero {z : ℂ} (hz : z ≠ -1) (hz' : z ≠ 1) : cay z ≠ 0 := by
  unfold cay
  exact div_ne_zero (by intro h; apply hz; linear_combination h)
    (sub_ne_zero.mpr hz'.symm)

private theorem cay_slit {z : ℂ} (hz : ‖z‖ ≤ 1) (h1 : z ≠ 1) (h2 : z ≠ -1) :
    cay z ∈ Complex.slitPlane := by
  have hre : 0 ≤ (cay z).re := by
    rw [cay_re]
    exact div_nonneg (by nlinarith [norm_nonneg z]) (Complex.normSq_nonneg _)
  rcases lt_or_eq_of_le hre with hh | hh
  · exact Complex.mem_slitPlane_iff.mpr (.inl hh)
  · refine Complex.mem_slitPlane_iff.mpr (.inr ?_)
    intro hi
    exact cay_ne_zero h2 h1 (Complex.ext (by simpa using hh.symm) (by simpa using hi))

private theorem psi_analytic {t : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ 1) (h1 : z ≠ 1) (h2 : z ≠ -1) : AnalyticAt ℂ (psi t) z := by
  have hc : AnalyticAt ℂ cay z := by
    unfold cay
    fun_prop (disch := exact sub_ne_zero.mpr h1.symm)
  unfold psi
  exact (analyticAt_const.mul ((analyticAt_clog (cay_slit hz h1 h2)).comp hc)).add
    analyticAt_const

private theorem psi_im (t : ℝ) (z : ℂ) :
    (psi t z).im = t / Real.pi * (cay z).arg + t / 2 := by
  simp [psi, Complex.mul_im, Complex.log_im]

private theorem psi_interior {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : ‖z‖ < 1) :
    psi t z ∈ strip t := by
  have hp : 0 < (cay z).re := by
    rw [cay_re]
    have hn : z ≠ 1 := by rintro rfl; simp at hz
    apply div_pos _ (Complex.normSq_pos.mpr (sub_ne_zero.mpr hn.symm))
    nlinarith [norm_nonneg z]
  have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hp))
  have hh := div_pos ht Real.pi_pos
  have he : (t / Real.pi) * (Real.pi / 2) = t / 2 := by field_simp
  change 0 < (psi t z).im ∧ (psi t z).im < t
  rw [psi_im]
  constructor
  · have := mul_lt_mul_of_pos_left harg.1 hh
    rw [mul_neg, he] at this
    linarith
  · have := mul_lt_mul_of_pos_left harg.2 hh
    rw [he] at this
    linarith

private theorem psi_boundary {t : ℝ} {z : ℂ} (hz : boundary z) :
    (psi t z).im = 0 ∨ (psi t z).im = t := by
  obtain ⟨hn, h1, h2⟩ := hz
  have hr : (cay z).re = 0 := by rw [cay_re, hn]; norm_num
  have hi : (cay z).im ≠ 0 := by
    intro h
    exact cay_ne_zero h2 h1 (Complex.ext (by simpa using hr) (by simpa using h))
  have he : (t / Real.pi) * (Real.pi / 2) = t / 2 := by field_simp
  rcases lt_or_gt_of_ne hi with h | h
  · left
    rw [psi_im, Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨hr, h⟩, mul_neg, he]
    ring
  · right
    rw [psi_im, Complex.arg_eq_pi_div_two_iff.mpr ⟨hr, h⟩, he]
    ring

private theorem uncay_minus_norm (z : ℂ) :
    ‖z+1‖ ^ 2 - ‖z-1‖ ^ 2 = 4 * z.re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  ring

private theorem uncay_disk {z : ℂ} (hz : 0 < z.re) : ‖uncay z‖ < 1 := by
  have hden : 0 < ‖z+1‖ := by
    apply norm_pos_iff.mpr
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have hh := uncay_minus_norm z
  rw [uncay, norm_div, div_lt_one hden]
  nlinarith [norm_nonneg (z-1)]

private theorem sig_im (t : ℝ) (w : ℂ) :
    (sig t w).im = Real.pi / t * (w.im - t / 2) := by
  simp [sig, Complex.mul_im]

private theorem sig_re (t : ℝ) (w : ℂ) :
    (sig t w).re = Real.pi / t * w.re := by
  simp [sig, Complex.mul_re]

private theorem sig_im_bound {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : w ∈ strip t) :
    |(sig t w).im| < Real.pi / 2 := by
  obtain ⟨hl, hu⟩ := hw
  have h := div_pos Real.pi_pos ht
  have he : (Real.pi / t) * (t / 2) = Real.pi / 2 := by field_simp
  rw [sig_im, abs_lt, mul_sub, he]
  constructor
  · linarith [mul_pos h hl]
  · linarith [mul_lt_mul_of_pos_left hu h, show Real.pi / t * t = Real.pi by field_simp]

private theorem exp_sig_pos {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : w ∈ strip t) :
    0 < (Complex.exp (sig t w)).re := by
  rw [Complex.exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp (sig_im_bound ht hw)))

private theorem phi_disk {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : w ∈ strip t) :
    ‖phi t w‖ < 1 := uncay_disk (exp_sig_pos ht hw)

private theorem uncay_cay {z : ℂ} (h : z ≠ 1) : uncay (cay z) = z := by
  have hd : 1 - z ≠ 0 := sub_ne_zero.mpr h.symm
  have hp : cay z + 1 = 2 / (1-z) := by unfold cay; field_simp; ring
  have hm : cay z - 1 = (2*z) / (1-z) := by unfold cay; field_simp; ring
  rw [uncay, hp, hm]
  field_simp

private theorem cay_uncay {z : ℂ} (h : z ≠ -1) : cay (uncay z) = z := by
  have hd : z + 1 ≠ 0 := by intro h'; apply h; linear_combination h'
  have hp : 1 + uncay z = (2*z) / (z+1) := by unfold uncay; field_simp; ring
  have hm : 1 - uncay z = 2 / (z+1) := by unfold uncay; field_simp; ring
  rw [cay, hp, hm]
  field_simp

private theorem phi_psi {t : ℝ} (ht : 0 < t) {z : ℂ} (h1 : z ≠ 1) (h2 : z ≠ -1) :
    phi t (psi t z) = z := by
  unfold phi
  have he : sig t (psi t z) = Complex.log (cay z) := by
    unfold sig psi
    push_cast
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp [ht', Real.pi_ne_zero] <;> ring
  rw [he, Complex.exp_log (cay_ne_zero h2 h1), uncay_cay h1]

private theorem psi_phi {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : w ∈ strip t) :
    psi t (phi t w) = w := by
  have hh : Complex.exp (sig t w) ≠ -1 := by
    intro he
    have hp := exp_sig_pos ht hw
    rw [he] at hp
    norm_num at hp
  have hb := abs_lt.mp (sig_im_bound ht hw)
  unfold psi phi
  rw [cay_uncay hh, Complex.log_exp (by linarith [Real.pi_pos, hb.1])
    (by linarith [Real.pi_pos, hb.2])]
  unfold sig
  push_cast
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp [ht', Real.pi_ne_zero] <;> ring

private theorem phi_continuousAt {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : w ∈ strip t) :
    ContinuousAt (phi t) w := by
  have hn : Complex.exp (sig t w) + 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hh
    linarith [exp_sig_pos ht hw]
  unfold phi uncay sig at *
  fun_prop


open OMA.S_mo_396492

private theorem strip_add_int {t : ℝ} {w : ℂ} (hw : w ∈ strip t) (k : ℤ) :
    w + (k : ℂ) ∈ strip t := by simpa [strip] using hw

private theorem exp_sig_closed_re {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : w ∈ closedStrip t) :
    0 ≤ (Complex.exp (sig t w)).re := by
  have hc : Real.pi / t * (t / 2) = Real.pi / 2 := by field_simp
  have hct : Real.pi / t * t = Real.pi := by field_simp
  have hm := div_pos Real.pi_pos ht
  obtain ⟨hl, hu⟩ := hw
  rw [Complex.exp_re]
  refine mul_nonneg (Real.exp_nonneg _) (Real.cos_nonneg_of_mem_Icc ?_)
  rw [sig_im, mul_sub, hc]
  constructor
  · linarith [mul_nonneg hm.le hl]
  · linarith [mul_le_mul_of_nonneg_left hu hm.le]

private theorem uncay_den_ne {v : ℂ} (hv : 0 ≤ v.re) : v + 1 ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  simp at hh
  linarith

private theorem uncay_norm_den (v : ℂ) :
    ‖v + 1‖ ^ 2 = ‖v‖ ^ 2 + 2 * v.re + 1 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im]
  ring

private theorem uncay_den_norm_bounds {v : ℂ} (hv : 0 ≤ v.re) :
    1 ≤ ‖v + 1‖ ∧ ‖v‖ ≤ ‖v + 1‖ := by
  have hh := uncay_norm_den v
  constructor <;> nlinarith [norm_nonneg v, norm_nonneg (v+1)]

private theorem phi_continuous_closed {t : ℝ} (ht : 0 < t) {w : ℂ}
    (hw : w ∈ closedStrip t) : AnalyticAt ℂ (phi t) w := by
  have hn := uncay_den_ne (exp_sig_closed_re ht hw)
  unfold phi uncay sig at *
  fun_prop

private theorem phi_edge_boundary {t : ℝ} (ht : 0 < t) {w : ℂ}
    (hw : w.im = 0 ∨ w.im = t) : boundary (phi t w) := by
  have hh : w ∈ closedStrip t := by
    rcases hw with h | h <;> exact ⟨by linarith, by linarith⟩
  let v := Complex.exp (sig t w)
  have hc : Real.pi / t * (t / 2) = Real.pi / 2 := by field_simp
  have hct : Real.pi / t * t = Real.pi := by field_simp
  have hr : v.re = 0 := by
    change (Complex.exp (sig t w)).re = 0
    rw [Complex.exp_re, sig_im, mul_sub, hc]
    rcases hw with h | h
    · simp [h, Real.cos_pi_div_two]
    · rw [h, hct, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Real.cos_pi_div_two, mul_zero]
  have hd := uncay_den_ne (exp_sig_closed_re ht hh)
  have hn := Complex.exp_ne_zero (sig t w)
  change ‖uncay v‖ = 1 ∧ uncay v ≠ 1 ∧ uncay v ≠ -1
  refine ⟨?_, ?_, ?_⟩
  · rw [uncay, norm_div, div_eq_iff (norm_ne_zero_iff.mpr hd), one_mul]
    have he := uncay_minus_norm v
    nlinarith [norm_nonneg (v+1), norm_nonneg (v-1)]
  · intro he
    rw [uncay, div_eq_iff hd, one_mul] at he
    have hbad : (-2 : ℂ) = 0 := by linear_combination he
    norm_num at hbad
  · intro he
    apply hn
    rw [uncay, div_eq_iff hd] at he
    linear_combination he / 2

private theorem phi_deficit {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : w ∈ strip t) :
    1 - ‖phi t w‖ ≤ 4 * Real.exp (-|(sig t w).re|) := by
  let v := Complex.exp (sig t w)
  have hv : 0 < v.re := exp_sig_pos ht hw
  have hb := uncay_den_norm_bounds hv.le
  have hd : 0 < ‖v + 1‖ := by linarith [hb.1]
  have he : 1 - ‖uncay v‖ ^ 2 = 4 * v.re / ‖v+1‖ ^ 2 := by
    rw [uncay, norm_div, div_pow, ← div_self (pow_ne_zero 2 hd.ne'), ← sub_div, uncay_minus_norm]
  have hq := phi_disk ht hw
  change ‖uncay v‖ < 1 at hq
  change 1 - ‖uncay v‖ ≤ _
  calc
    1 - ‖uncay v‖ ≤ 1 - ‖uncay v‖ ^ 2 := by nlinarith [norm_nonneg (uncay v)]
    _ = 4 * v.re / ‖v+1‖ ^ 2 := he
    _ ≤ 4 * Real.exp (-|(sig t w).re|) := by
      have hnorm : ‖v‖ = Real.exp (sig t w).re := Complex.norm_exp _
      have hvr := Complex.re_le_norm v
      by_cases hh : 0 ≤ (sig t w).re
      · rw [abs_of_nonneg hh, Real.exp_neg, div_le_iff₀ (by positivity)]
        have hpow := pow_le_pow_left₀ (norm_nonneg v) hb.2 2
        rw [hnorm] at hpow hvr
        have hp := Real.exp_pos (sig t w).re
        calc
          4 * v.re ≤ 4 * Real.exp (sig t w).re := by linarith
          _ = (4 * (Real.exp (sig t w).re)⁻¹) * (Real.exp (sig t w).re) ^ 2 := by field_simp
          _ ≤ _ := by gcongr
      · rw [abs_of_neg (lt_of_not_ge hh), neg_neg, div_le_iff₀ (by positivity)]
        have hpow : 1 ≤ ‖v + 1‖ ^ 2 := by nlinarith [hb.1]
        rw [hnorm] at hvr
        exact (mul_le_mul_of_nonneg_left hvr (by norm_num)).trans
          (le_mul_of_one_le_right (by positivity) hpow)

set_option maxHeartbeats 600000 in
private theorem orbit_summable {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : w ∈ strip t) :
    Summable (fun k : ℤ ↦ 1 - ‖phi t (w + (k : ℂ))‖) := by
  let c := Real.pi / t
  have hc : 0 < c := div_pos Real.pi_pos ht
  have hs : Summable fun k : ℤ ↦ Real.exp (-c * |(k : ℝ)|) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hs' := Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hc)
    constructor <;> apply hs'.congr <;> intro n <;>
      simp only [Int.cast_natCast, Int.cast_neg, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), mul_comm (-c)]
  refine Summable.of_nonneg_of_le
    (f := fun k : ℤ ↦ (4 * Real.exp (c * |w.re|)) * Real.exp (-c * |(k : ℝ)|))
    (fun k ↦ sub_nonneg.mpr (phi_disk ht (strip_add_int hw k)).le) ?_ (hs.mul_left _)
  intro k
  apply (phi_deficit ht (strip_add_int hw k)).trans
  rw [sig_re, Complex.add_re, Complex.intCast_re]
  change 4 * Real.exp (-|c * (w.re + (k : ℝ))|) ≤ _
  rw [abs_mul, abs_of_pos hc, mul_assoc, ← Real.exp_add]
  gcongr
  have hh : |(k : ℝ)| ≤ |w.re + (k : ℝ)| + |w.re| := by
    simpa [abs_neg] using abs_add_le (w.re + (k : ℝ)) (-w.re)
  nlinarith [mul_le_mul_of_nonneg_left hh hc.le]

private def fundamental (t : ℝ) : Set ℂ :=
  Complex.reProdIm (Icc 0 1) (Icc 0 t)

private theorem fundamental_compact (t : ℝ) : IsCompact (fundamental t) :=
  isCompact_Icc.reProdIm isCompact_Icc

private theorem fundamental_rep {t : ℝ} {w : ℂ} (hw : w ∈ closedStrip t) :
    ∃ p ∈ fundamental t, ∃ k : ℤ, p + (k : ℂ) = w := by
  let k := ⌊w.re⌋
  refine ⟨w - (k : ℂ), ?_, k, sub_add_cancel _ _⟩
  change ((w - (k : ℂ)).re ∈ Icc (0 : ℝ) 1) ∧ ((w - (k : ℂ)).im ∈ Icc (0 : ℝ) t)
  rw [Complex.sub_re, Complex.sub_im, Complex.intCast_re, Complex.intCast_im, sub_zero]
  refine ⟨⟨sub_nonneg.mpr (Int.floor_le _), ?_⟩, hw⟩
  have h := Int.lt_floor_add_one w.re
  change w.re - (⌊w.re⌋ : ℝ) ≤ 1
  linarith

private theorem periodic_order {Q : ℂ → ℂ} (hp : Function.Periodic Q 1) (w : ℂ) (k : ℤ) :
    meromorphicOrderAt Q (w + (k : ℂ)) = meromorphicOrderAt Q w := by
  rw [← meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt]
  congr 1
  funext z
  simpa using hp.int_mul k z

private theorem finite_pole_representatives {t : ℝ} (ht : 0 < t) {Q : Fin 3 → ℂ → ℂ}
    (hm : ∀ j, Meromorphic (Q j)) (hp : ∀ j, Function.Periodic (Q j) 1) :
    ∃ S : Finset ℂ, S.Nonempty ∧ (∀ p ∈ S, p ∈ strip t) ∧
      ∃ N : ℕ, 0 < N ∧ ∀ j w, w ∈ strip t → meromorphicOrderAt (Q j) w < 0 →
        ∃ p ∈ S, ∃ k : ℤ, p + (k : ℂ) = w ∧
          ((-(N : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (Q j) w := by
  classical
  let S₀ := {p ∈ fundamental t | p ∈ strip t ∧ ∃ j, meromorphicOrderAt (Q j) p < 0}
  have hfin : S₀.Finite := by
    let T (j : Fin 3) := Function.support (MeromorphicOn.divisor (Q j) (fundamental t))
    have htfin (j : Fin 3) : (T j).Finite := by
      have hh : MeromorphicOn (Q j) (fundamental t) := fun p _ ↦ hm j p
      exact hh.divisor_support_finite_of_subset (fundamental_compact t) (subset_refl _)
    apply (Set.finite_iUnion htfin).subset
    rintro p ⟨hp, -, j, hj⟩
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    have hne : meromorphicOrderAt (Q j) p ≠ ⊤ := ne_of_lt (hj.trans_le le_top)
    rw [Function.mem_support, MeromorphicOn.divisor_apply (fun p _ ↦ hm j p) hp]
    intro hz
    apply hj.ne
    rw [← WithTop.coe_untop₀_of_ne_top hne, hz]
    rfl
  let mid : ℂ := ⟨0, t / 2⟩
  let S := insert mid hfin.toFinset
  have hstr (p : ℂ) (hp : p ∈ S) : p ∈ strip t := by
    rcases Finset.mem_insert.mp hp with he | hS
    · subst p
      exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    · exact (hfin.mem_toFinset.mp hS).2.1
  let M (p : ℂ) (j : Fin 3) := (-(meromorphicOrderAt (Q j) p).untop₀).toNat
  let N := 1 + S.sum fun p ↦ ∑ j, M p j
  refine ⟨S, ⟨mid, Finset.mem_insert_self _ _⟩, hstr, N, by dsimp [N]; omega, ?_⟩
  intro j w hw ho
  obtain ⟨p, hp₁, k, hk⟩ := fundamental_rep (show w ∈ closedStrip t from ⟨hw.1.le, hw.2.le⟩)
  have hi : p.im = w.im := by rw [← hk, Complex.add_im, Complex.intCast_im, add_zero]
  have hp₂ : p ∈ strip t := by change 0 < p.im ∧ p.im < t; rw [hi]; exact hw
  have horg : meromorphicOrderAt (Q j) p = meromorphicOrderAt (Q j) w := by
    rw [← periodic_order (hp j) p k, hk]
  have hpo : meromorphicOrderAt (Q j) p < 0 := horg ▸ ho
  have hps : p ∈ S := Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr ⟨hp₁, hp₂, j, hpo⟩)
  have hlo : M p j ≤ N := by
    have h₁ : M p j ≤ ∑ j', M p j' :=
      Finset.single_le_sum (f := M p) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have h₂ : (∑ j', M p j') ≤ S.sum fun p' ↦ ∑ j', M p' j' :=
      Finset.single_le_sum (f := fun p' ↦ ∑ j', M p' j') (fun _ _ ↦ Nat.zero_le _) hps
    dsimp [N]
    omega
  refine ⟨p, hps, k, hk, ?_⟩
  have hne : meromorphicOrderAt (Q j) p ≠ ⊤ := ne_of_lt (hpo.trans_le le_top)
  rw [← horg, ← WithTop.coe_untop₀_of_ne_top hne]
  push_cast
  apply WithTop.coe_le_coe.mpr
  change -(N : ℤ) ≤ _
  dsimp [M] at hlo
  omega

private theorem factor_den_sq (a z : ℂ) :
    ‖1 - star a * z‖ ^ 2 - ‖a - z‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

private theorem factor_norm {a z : ℂ} (hd : 1 - star a * z ≠ 0) :
    ‖blaschkeFactor a z‖ = ‖a - z‖ / ‖1 - star a * z‖ := by
  by_cases ha : a = 0
  · simp [ha, blaschkeFactor]
  rw [blaschkeFactor, if_neg ha, norm_mul, norm_div, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (norm_nonneg a), div_self (norm_ne_zero_iff.mpr ha),
    one_mul]

private theorem factor_den_ne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - star a * z ≠ 0 := by
  intro h
  have hh := congrArg norm (sub_eq_zero.mp h)
  rw [norm_one, norm_mul, norm_star] at hh
  nlinarith [mul_le_mul_of_nonneg_left hz (norm_nonneg a)]

private theorem factor_norm_le {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖blaschkeFactor a z‖ ≤ 1 := by
  have hd := factor_den_ne ha hz
  rw [factor_norm hd, div_le_one (norm_pos_iff.mpr hd)]
  have hn : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    apply mul_nonneg <;> nlinarith [norm_nonneg a, norm_nonneg z]
  have hh := factor_den_sq a z
  nlinarith [norm_nonneg (a - z), norm_nonneg (1 - star a * z)]

private theorem factor_norm_eq {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) :
    ‖blaschkeFactor a z‖ = 1 := by
  have hd := factor_den_ne ha hz.le
  rw [factor_norm hd, div_eq_iff (norm_ne_zero_iff.mpr hd), one_mul]
  have hh := factor_den_sq a z
  rw [hz] at hh
  nlinarith [norm_nonneg (a - z), norm_nonneg (1 - star a * z)]

private theorem factor_zero_iff {a z : ℂ} (hd : 1 - star a * z ≠ 0) :
    blaschkeFactor a z = 0 ↔ z = a := by
  rw [← norm_eq_zero, factor_norm hd, div_eq_zero_iff]
  rw [or_iff_left (norm_ne_zero_iff.mpr hd), norm_eq_zero, sub_eq_zero, eq_comm]

private theorem factor_analytic {a z : ℂ} (hd : 1 - star a * z ≠ 0) :
    AnalyticAt ℂ (blaschkeFactor a) z := by
  unfold blaschkeFactor
  split <;> fun_prop

private theorem factor_close {a z : ℂ} (hd : 1 - star a * z ≠ 0) (ha : ‖a‖ ≤ 1) :
    ‖blaschkeFactor a z - 1‖ ≤
      (1 - ‖a‖) * (1 + ‖z‖) / ‖1 - star a * z‖ := by
  by_cases h : a = 0
  · simpa [h, blaschkeFactor, add_comm] using norm_sub_le z 1
  have hh : star a = (‖a‖ : ℂ) * ((‖a‖ : ℂ) / a) := by
    rw [← mul_div_assoc, eq_div_iff h, mul_comm (star a), Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, pow_two, Complex.ofReal_mul]
  have he : blaschkeFactor a z - 1 =
      ((‖a‖ : ℂ) - 1) * (1 + ((‖a‖ : ℂ) / a) * z) / (1 - star a * z) := by
    rw [blaschkeFactor, if_neg h, ← mul_div_assoc, div_sub_one hd, eq_div_iff hd, div_mul_cancel₀ _ hd]
    have hv : ((‖a‖ : ℂ) / a) * a = ‖a‖ := div_mul_cancel₀ _ h
    calc
      (‖a‖ : ℂ) / a * (a - z) - (1 - star a * z) =
          (‖a‖ : ℂ) - (‖a‖ : ℂ) / a * z - (1 - star a * z) := by rw [mul_sub, hv]
      _ = _ := by rw [hh]; ring
  have hx : ((‖a‖ : ℂ) - 1) = ((‖a‖ - 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [he, norm_div, norm_mul, hx, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ha), neg_sub]
  have hb := norm_add_le (1 : ℂ) (((‖a‖ : ℂ) / a) * z)
  rw [norm_one, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg a), div_self (norm_ne_zero_iff.mpr h), one_mul] at hb
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ha)) (norm_nonneg _)

private def factorRegion {ι : Type*} (a : ι → ℂ) (z : ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ ‖1 - star (a i) * z‖

private def blaschkeProduct {ι : Type*} (a : ι → ℂ) (z : ℂ) : ℂ :=
  ∏' i, blaschkeFactor (a i) z

private theorem factor_den_lipschitz {a z w : ℂ} (ha : ‖a‖ ≤ 1) :
    ‖1 - star a * z‖ ≤ ‖1 - star a * w‖ + ‖w - z‖ := by
  have he : (1 - star a * z) - (1 - star a * w) = star a * (w - z) := by ring
  have h := norm_le_insert' (1 - star a * z) (1 - star a * w)
  rw [he, norm_mul, norm_star] at h
  exact h.trans (add_le_add_right
    (mul_le_of_le_one_left (norm_nonneg _) ha) _)

private theorem factorRegion_disk {ι : Type*} {a : ι → ℂ} (ha : ∀ i, ‖a i‖ < 1)
    {z : ℂ} (hz : ‖z‖ < 1) : factorRegion a z := by
  refine ⟨1 - ‖z‖, sub_pos.mpr hz, fun i ↦ ?_⟩
  have h := factor_den_lipschitz (z := 0) (w := z) (ha i).le
  simp only [mul_zero, sub_zero, norm_one] at h
  linarith

private theorem factor_bound_local {ι : Type*} {a : ι → ℂ} (ha : ∀ i, ‖a i‖ < 1)
    {z : ℂ} (hz : factorRegion a z) :
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ w ∈ U, ‖w‖ ≤ K ∧ ∀ i, δ ≤ ‖1 - star (a i) * w‖ := by
  obtain ⟨δ, hp, hδ⟩ := hz
  have hr : 0 < min 1 (δ / 2) := lt_min (by norm_num) (by positivity)
  refine ⟨Metric.ball z (min 1 (δ/2)), Metric.isOpen_ball, Metric.mem_ball_self hr,
    δ/2, ‖z‖+1, by positivity, by positivity, ?_⟩
  intro w hw
  have hw' := Metric.mem_ball.mp hw
  rw [dist_eq_norm] at hw'
  refine ⟨?_, fun i ↦ ?_⟩
  · have hh := norm_le_insert' w z
    linarith [lt_of_lt_of_le hw' (min_le_left _ _)]
  · have hh := factor_den_lipschitz (z := z) (w := w) (ha i).le
    linarith [hδ i, lt_of_lt_of_le hw' (min_le_right _ _)]

private theorem factor_differences_summable {ι : Type*} {a : ι → ℂ} (ha : ∀ i, ‖a i‖ < 1)
    (hs : Summable fun i ↦ 1 - ‖a i‖) {z : ℂ} (hz : factorRegion a z) :
    Summable (fun i ↦ ‖blaschkeFactor (a i) z - 1‖) := by
  obtain ⟨δ, hp, hδ⟩ := hz
  refine Summable.of_nonneg_of_le (f := fun i ↦ (1 - ‖a i‖) * (1 + ‖z‖) / δ)
    (fun _ ↦ norm_nonneg _) ?_ ((hs.mul_right _).div_const _)
  intro i
  have hd : 1 - star (a i) * z ≠ 0 := norm_pos_iff.mp (hp.trans_le (hδ i))
  exact (factor_close hd (ha i).le).trans
    (div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr (ha i).le) (by positivity)) hp (hδ i))

private theorem blaschke_hasProd {ι : Type*} {a : ι → ℂ} (ha : ∀ i, ‖a i‖ < 1)
    (hs : Summable fun i ↦ 1 - ‖a i‖) {z : ℂ} (hz : factorRegion a z) :
    HasProd (fun i ↦ blaschkeFactor (a i) z) (blaschkeProduct a z) := by
  simpa only [add_sub_cancel, blaschkeProduct] using
    (multipliable_one_add_of_summable (factor_differences_summable ha hs hz)).hasProd

private theorem blaschke_ne_zero {ι : Type*} {a : ι → ℂ} (ha : ∀ i, ‖a i‖ < 1)
    (hs : Summable fun i ↦ 1 - ‖a i‖) {z : ℂ} (hz : factorRegion a z)
    (hne : ∀ i, z ≠ a i) : blaschkeProduct a z ≠ 0 := by
  obtain ⟨δ, hp, hδ⟩ := hz
  have hb (i) : blaschkeFactor (a i) z ≠ 0 :=
    mt (factor_zero_iff (norm_pos_iff.mp (hp.trans_le (hδ i)))).mp (hne i)
  simpa only [add_sub_cancel, blaschkeProduct] using
    tprod_one_add_ne_zero_of_summable (fun i ↦ by simpa only [add_sub_cancel] using hb i)
      (factor_differences_summable ha hs ⟨δ, hp, hδ⟩)

private theorem blaschke_analytic {ι : Type*} {a : ι → ℂ} (ha : ∀ i, ‖a i‖ < 1)
    (hs : Summable fun i ↦ 1 - ‖a i‖) {z : ℂ} (hz : factorRegion a z) :
    AnalyticAt ℂ (blaschkeProduct a) z := by
  obtain ⟨U, ho, hzU, δ, K, hp, hK, hU⟩ := factor_bound_local ha hz
  have hden (i) (w) (hw : w ∈ U) : 1 - star (a i) * w ≠ 0 :=
    norm_pos_iff.mp (hp.trans_le ((hU w hw).2 i))
  have hs' : Summable (fun i ↦ (1 - ‖a i‖) * (1 + K) / δ) := (hs.mul_right _).div_const _
  have ht := hs'.hasProdLocallyUniformlyOn_one_add (f := fun i w ↦ blaschkeFactor (a i) w - 1)
    ho (.of_forall fun i w hw ↦ ?_) (fun i w hw ↦
      ((factor_analytic (hden i w hw)).continuousAt.sub continuousAt_const).continuousWithinAt)
  · simp only [add_sub_cancel] at ht
    have hd := ht.differentiableOn (.of_forall fun s ↦ by
      simpa only [Finset.prod_fn] using DifferentiableOn.finsetProd
        (fun i _ w hw ↦ (factor_analytic (hden i w hw)).differentiableAt.differentiableWithinAt)) ho
    exact hd.analyticOnNhd ho z hzU
  · have hnn := sub_nonneg.mpr (ha i).le
    apply (factor_close (hden i w hw) (ha i).le).trans
    apply (div_le_div_of_nonneg_left (by positivity) hp ((hU w hw).2 i)).trans
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right (hU w hw).1 1) hnn) hp.le

private theorem blaschke_norm_le {ι : Type*} {a : ι → ℂ} (ha : ∀ i, ‖a i‖ < 1)
    (hs : Summable fun i ↦ 1 - ‖a i‖) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖blaschkeProduct a z‖ ≤ 1 := by
  have ht := (continuous_norm.tendsto (blaschkeProduct a z)).comp
    (blaschke_hasProd ha hs (factorRegion_disk ha hz))
  apply le_of_tendsto ht
  exact .of_forall fun s ↦ by
    change ‖∏ i ∈ s, blaschkeFactor (a i) z‖ ≤ 1
    rw [norm_prod]
    exact Finset.prod_le_one (fun i _ ↦ norm_nonneg _) (fun i _ ↦ factor_norm_le (ha i) hz.le)

private theorem blaschke_norm_eq {ι : Type*} {a : ι → ℂ} (ha : ∀ i, ‖a i‖ < 1)
    (hs : Summable fun i ↦ 1 - ‖a i‖) {z : ℂ} (hz : ‖z‖ = 1) (hR : factorRegion a z) :
    ‖blaschkeProduct a z‖ = 1 := by
  have ht := (continuous_norm.tendsto (blaschkeProduct a z)).comp (blaschke_hasProd ha hs hR)
  have he : (fun s : Finset ι ↦ ‖∏ i ∈ s, blaschkeFactor (a i) z‖) = fun _ ↦ 1 := by
    ext s
    simp [norm_prod, factor_norm_eq (ha _) hz]
  change Tendsto (fun s : Finset ι ↦ ‖∏ i ∈ s, blaschkeFactor (a i) z‖) _ _ at ht
  rw [he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

private theorem blaschke_symbol {ι : Type*} [Countable ι] [Infinite ι]
    {a : ι → ℂ} (ha : ∀ i, ‖a i‖ < 1) (hs : Summable fun i ↦ 1 - ‖a i‖) :
    IsInfiniteBlaschke (fun z : Disk ↦ (z : ℂ) * blaschkeProduct a z ^ 2) := by
  let b : Fin 2 × ι → ℂ := fun p ↦ a p.2
  have hb (p) : ‖b p‖ < 1 := ha p.2
  have hbs : Summable fun p ↦ 1 - ‖b p‖ := by
    apply (summable_prod_of_nonneg (fun p ↦ sub_nonneg.mpr (hb p).le)).mpr
    exact ⟨fun _ ↦ hs, Summable.of_finite⟩
  let e : ℕ ≃ Fin 2 × ι := Classical.choice inferInstance
  let c : ℕ → Disk
    | 0 => ⟨0, by simp⟩
    | n + 1 => ⟨b (e n), by simpa [Metric.mem_ball, dist_zero_right] using hb (e n)⟩
  have hc : Summable (fun k ↦ 1 - ‖(c k : ℂ)‖) := by
    apply (summable_nat_add_iff (f := fun k : ℕ ↦ 1 - ‖(c k : ℂ)‖) 1).mp
    change Summable ((fun p ↦ 1 - ‖b p‖) ∘ e)
    exact e.summable_iff.mpr hbs
  refine ⟨1, c, norm_one, hc, ?_⟩
  intro z
  have hz : ‖(z : ℂ)‖ < 1 := by
    have h := z.property
    change dist (z : ℂ) 0 < 1 at h
    rwa [dist_zero_right] at h
  have hB := blaschke_hasProd ha hs (factorRegion_disk ha hz)
  have hP := blaschke_hasProd hb hbs (factorRegion_disk hb hz)
  have he : blaschkeProduct b z = blaschkeProduct a z ^ 2 := by
    have h := hP.prod_fiberwise (fun _ ↦ hB)
    have hfin := hasProd_fintype (fun _ : Fin 2 ↦ blaschkeProduct a z)
    exact h.unique (by simpa [Fin.prod_univ_two, pow_two] using hfin)
  rw [he] at hP
  have hlim := (e.hasProd_iff.mpr hP).tendsto_prod_nat
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h0 : blaschkeFactor (c 0) z = z := by simp [c, blaschkeFactor]
  simp only [Finset.prod_range_succ', one_mul, h0]
  change Tendsto (fun n ↦ (∏ i ∈ Finset.range n, blaschkeFactor (b (e i)) z) * (z : ℂ))
    atTop (𝓝 ((z : ℂ) * blaschkeProduct a z ^ 2))
  rw [mul_comm (z : ℂ)]
  exact hlim.mul tendsto_const_nhds

private theorem blaschke_eventually_ne_zero {ι : Type*} {a : ι → ℂ} (ha : ∀ i, ‖a i‖ < 1)
    (hs : Summable fun i ↦ 1 - ‖a i‖) {z : ℂ} (hz : ‖z‖ < 1) :
    ∀ᶠ w in 𝓝[≠] z, blaschkeProduct a w ≠ 0 := by
  let r := (‖z‖ + 1) / 2
  have hr : ‖z‖ < r ∧ r < 1 := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  let T := {i | ‖a i‖ ≤ r}
  have hT : T.Finite := by
    have h := hs.tendsto_cofinite_zero.eventually_lt_const (sub_pos.mpr hr.2)
    have he : ∀ᶠ i in cofinite, r < ‖a i‖ := by
      filter_upwards [h] with i hi
      linarith
    simpa only [T, not_lt] using eventually_cofinite.mp he
  have hc := ((hT.image a).sdiff (t := {z})).isClosed.isOpen_compl.mem_nhds
    (show z ∈ (a '' T \ {z})ᶜ by simp)
  have hw : ∀ᶠ w : ℂ in 𝓝 z, ‖w‖ < r :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hr.1
  have hc' : ∀ᶠ w : ℂ in 𝓝 z, w ∈ (a '' T \ {z})ᶜ := hc
  filter_upwards [hw.filter_mono nhdsWithin_le_nhds, hc'.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with w hw hc hne
  apply blaschke_ne_zero ha hs (factorRegion_disk ha (hw.trans hr.2))
  intro i hi
  have hiT : i ∈ T := by
    change ‖a i‖ ≤ r
    rw [← hi]
    exact hw.le
  exact hc ⟨⟨i, hiT, hi.symm⟩, hne⟩

private theorem factor_uncay {v w : ℂ} (hv : 0 < v.re) (hw : 0 ≤ w.re) :
    ‖blaschkeFactor (uncay v) (uncay w)‖ = ‖v-w‖ / ‖star v + w‖ := by
  have hvd := uncay_den_ne hv.le
  have hwd := uncay_den_ne hw
  have hvs : star v + 1 ≠ 0 := uncay_den_ne (by simpa [Complex.star_def] using hv.le)
  have hs : star ((v - 1) / (v + 1)) = (star v - 1) / (star v + 1) := by
    rw [star_div₀, star_sub, star_add, star_one]
  have he : uncay v - uncay w = 2 * (v-w) / ((v+1)*(w+1)) := by
    unfold uncay
    field_simp
    ring
  have hd : 1 - star (uncay v) * uncay w = 2 * (star v + w) / ((star v + 1) * (w+1)) := by
    unfold uncay
    rw [hs]
    field_simp
    ring
  have hn : star v + w ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hre
    linarith
  have hden : 1 - star (uncay v) * uncay w ≠ 0 := by
    rw [hd]
    exact div_ne_zero (mul_ne_zero (by norm_num) hn) (mul_ne_zero hvs hwd)
  rw [factor_norm hden, he, hd, show star v + 1 = star (v+1) from by rw [star_add, star_one]]
  simp only [norm_div, norm_mul, norm_star]
  have h2 : ‖(2 : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (by norm_num)
  field_simp [h2, norm_ne_zero_iff.mpr hvd, norm_ne_zero_iff.mpr hwd, norm_ne_zero_iff.mpr hn] <;> ring

private theorem exp_sig_add_one (t : ℝ) (w : ℂ) :
    Complex.exp (sig t (w+1)) = (Real.exp (Real.pi / t) : ℂ) * Complex.exp (sig t w) := by
  have he : sig t (w+1) = ((Real.pi / t : ℝ) : ℂ) + sig t w := by unfold sig; ring
  rw [he, Complex.exp_add, Complex.ofReal_exp]

private theorem factor_shift_norm {t : ℝ} (ht : 0 < t) {v w : ℂ}
    (hv : v ∈ strip t) (hw : w ∈ closedStrip t) :
    ‖blaschkeFactor (phi t (v+1)) (phi t (w+1))‖ =
      ‖blaschkeFactor (phi t v) (phi t w)‖ := by
  have hv' : v+1 ∈ strip t := by simpa [strip] using hv
  have hw' : w+1 ∈ closedStrip t := by simpa [closedStrip] using hw
  unfold phi
  rw [factor_uncay (exp_sig_pos ht hv') (exp_sig_closed_re ht hw'),
    factor_uncay (exp_sig_pos ht hv) (exp_sig_closed_re ht hw),
    exp_sig_add_one, exp_sig_add_one, ← mul_sub, star_mul, show star ((Real.exp (Real.pi / t) : ℝ) : ℂ) = (Real.exp (Real.pi / t) : ℂ) from by rw [Complex.star_def, Complex.conj_ofReal], mul_comm
      (star (Complex.exp (sig t v))), ← mul_add, norm_mul, norm_mul]
  exact mul_div_mul_left _ _ (norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr
    (Real.exp_ne_zero _)))

private theorem boundary_den_from_orbit {t : ℝ} (ht : 0 < t) {v : ℂ} (hv : v ∈ strip t)
    {z : ℂ} (hz : boundary z) :
    factorRegion (fun k : ℤ ↦ phi t (v + (k : ℂ))) z := by
  let d := Complex.exp (sig t v)
  have hdr : 0 < d.re := exp_sig_pos ht hv
  let L (x : ℝ) := (x : ℂ) * d + ((1-x : ℝ) : ℂ)
  let C (x : ℝ) := ((x : ℂ) * d - ((1-x : ℝ) : ℂ)) / L x
  have hn (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : L x ≠ 0 := by
    have hl : (L x).re = x * d.re + (1-x) := by simp [L, Complex.mul_re]
    intro hh
    rw [hh, Complex.zero_re] at hl
    rcases eq_or_lt_of_le hx.1 with he | hp
    · rw [← he] at hl
      norm_num at hl
    · linarith [mul_pos hp hdr, hx.2]
  have hnorm (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) : ‖C x‖ < 1 := by
    let r := x / (1-x)
    have hr : 0 < r := div_pos hx0 (sub_pos.mpr hx1)
    have hden : (r : ℂ) * d + 1 ≠ 0 := uncay_den_ne (by
      simpa [Complex.mul_re] using (mul_pos hr hdr).le)
    have hC : C x = uncay ((r : ℂ) * d) := by
      unfold C L uncay r
      push_cast
      have hx' : (1 - (x : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx1.ne')
      field_simp <;> ring
    rw [hC]
    apply uncay_disk
    simpa [Complex.mul_re] using mul_pos hr hdr
  have h0 : C 0 = -1 := by norm_num [C, L]
  have h1 : C 1 = 1 := by simp [C, L, d, Complex.exp_ne_zero]
  let H (x : ℝ) := ‖1 - star (C x) * z‖
  have hp (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < H x := by
    apply norm_pos_iff.mpr
    rcases eq_or_lt_of_le hx.1 with he | hlt
    · rw [← he, h0, star_neg, star_one, neg_mul, one_mul, sub_neg_eq_add]
      intro hh
      apply hz.2.2
      linear_combination hh
    · rcases eq_or_lt_of_le hx.2 with he | hlt'
      · rw [he, h1, star_one, one_mul]
        exact sub_ne_zero.mpr hz.2.1.symm
      · exact factor_den_ne (hnorm x hlt hlt') hz.1.le
  have hc : ContinuousOn H (Icc 0 1) := by
    intro x hx
    have hcx : ContinuousAt C x := by
      have hh := hn x hx
      unfold L at hh
      unfold C L
      fun_prop
    unfold H
    fun_prop
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc
  refine ⟨H x, hp x hx, fun k ↦ ?_⟩
  let r := Real.exp (Real.pi / t * (k : ℝ))
  have hr : 0 < r := Real.exp_pos _
  let y := r / (1+r)
  have hyr : 0 < y := div_pos hr (by positivity)
  have hy1 : y < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hexp : Complex.exp (sig t (v + (k : ℂ))) = (r : ℂ) * d := by
    have he : sig t (v+(k : ℂ)) = ((Real.pi / t * (k : ℝ) : ℝ) : ℂ) + sig t v := by
      unfold sig
      push_cast
      ring
    rw [he, Complex.exp_add, Complex.ofReal_exp]
  have hyC : C y = phi t (v+(k : ℂ)) := by
    unfold C L phi
    rw [hexp]
    have hnr : (1+r : ℝ) ≠ 0 := by positivity
    have hyc : (y : ℂ) = (r : ℂ) / (1+(r : ℂ)) := by unfold y; push_cast; rfl
    have hsub : ((1-y : ℝ) : ℂ) = 1 / (1+(r : ℂ)) := by
      have he : 1-y = 1/(1+r) := by unfold y; field_simp; ring
      rw [he]
      push_cast
      rfl
    rw [hyc, hsub]
    unfold uncay
    have hnr' : 1 + (r : ℂ) ≠ 0 := by exact_mod_cast hnr
    have hnd : (r : ℂ) * d + 1 ≠ 0 := uncay_den_ne (by
      simpa [Complex.mul_re] using (mul_pos hr hdr).le)
    field_simp <;> ring
  have hle : H x ≤ H y := hmin (show y ∈ Icc (0 : ℝ) 1 from ⟨hyr.le, hy1.le⟩)
  simpa only [H, hyC] using hle

private theorem blaschke_symbol_pow {ι : Type*} [Countable ι] [Infinite ι]
    {a : ι → ℂ} (ha : ∀ i, ‖a i‖ < 1) (hs : Summable fun i ↦ 1 - ‖a i‖)
    {N : ℕ} (hN : 0 < N) :
    IsInfiniteBlaschke (fun z : Disk ↦ (z : ℂ) * (blaschkeProduct a z ^ N) ^ 2) := by
  letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let b : Fin N × ι → ℂ := fun p ↦ a p.2
  have hb (p) : ‖b p‖ < 1 := ha p.2
  have hbs : Summable fun p ↦ 1 - ‖b p‖ :=
    (summable_prod_of_nonneg (fun p ↦ sub_nonneg.mpr (hb p).le)).mpr
      ⟨fun _ ↦ hs, Summable.of_finite⟩
  have he (z : Disk) : blaschkeProduct b z = blaschkeProduct a z ^ N := by
    have hz : ‖(z : ℂ)‖ < 1 := by
      have h := z.property
      change dist (z : ℂ) 0 < 1 at h
      rwa [dist_zero_right] at h
    have hB := blaschke_hasProd ha hs (factorRegion_disk ha hz)
    have hP := blaschke_hasProd hb hbs (factorRegion_disk hb hz)
    have hfin := hasProd_fintype (fun _ : Fin N ↦ blaschkeProduct a z)
    exact (hP.prod_fiberwise (fun _ ↦ hB)).unique (by simpa using hfin)
  simpa only [he] using blaschke_symbol hb hbs

private theorem psi_tendsto_punctured {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (psi t) (𝓝[≠] z) (𝓝[≠] psi t z) := by
  have hends {x : ℂ} (hx : ‖x‖ < 1) : x ≠ 1 ∧ x ≠ -1 := by
    constructor <;> rintro rfl <;> simp at hx
  obtain ⟨h₁, h₂⟩ := hends hz
  refine tendsto_nhdsWithin_iff.mpr ⟨
    (psi_analytic hz.le h₁ h₂).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  have h : ∀ᶠ w : ℂ in 𝓝 z, ‖w‖ < 1 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hz
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hne
  intro he
  have ha := congrArg (phi t) (show psi t w = psi t z from he)
  rw [phi_psi ht (hends hw).1 (hends hw).2, phi_psi ht h₁ h₂] at ha
  exact hne ha

private theorem hasProd_norm_reindex {ι : Type*} (e : ι ≃ ι)
    {f g : ι → ℂ} {P Q : ℂ} (hf : HasProd f P) (hg : HasProd g Q)
    (he : ∀ i, ‖f (e i)‖ = ‖g i‖) : ‖P‖ = ‖Q‖ := by
  have h : HasProd ((fun i ↦ ‖f i‖) ∘ e) ‖P‖ := e.hasProd_iff.mpr hf.norm
  have heq : ((fun i ↦ ‖f i‖) ∘ e) = (fun i ↦ ‖g i‖) := funext he
  have hh : HasProd (fun i ↦ ‖g i‖) ‖P‖ := heq ▸ h
  exact hh.unique hg.norm

private theorem orbit_factor_shift {t : ℝ} (ht : 0 < t) {S : Finset ℂ}
    (hS : ∀ p ∈ S, p ∈ strip t) (w : ℂ) (hw : w ∈ strip t) (p : S) (k : ℤ) :
    ‖blaschkeFactor (phi t ((p : ℂ) + ((k + 1 : ℤ) : ℂ))) (phi t (w+1))‖ =
      ‖blaschkeFactor (phi t ((p : ℂ) + (k : ℂ))) (phi t w)‖ := by
  have hk : (p : ℂ) + (((k + 1 : ℤ) : ℂ)) = ((p : ℂ) + (k : ℂ)) + 1 := by push_cast; ring
  rw [hk]
  exact factor_shift_norm ht (strip_add_int (hS _ p.property) k) ⟨hw.1.le, hw.2.le⟩

private def orbitFactors (t : ℝ) (S : Finset ℂ) (p : S × ℤ) : ℂ :=
  phi t ((p.1 : ℂ) + (p.2 : ℂ))

private theorem orbitFactors_disk {t : ℝ} (ht : 0 < t) {S : Finset ℂ}
    (hS : ∀ p ∈ S, p ∈ strip t) (p : S × ℤ) : ‖orbitFactors t S p‖ < 1 :=
  phi_disk ht (strip_add_int (hS _ p.1.property) p.2)

private theorem orbitFactors_summable {t : ℝ} (ht : 0 < t) {S : Finset ℂ}
    (hS : ∀ p ∈ S, p ∈ strip t) : Summable fun p ↦ 1 - ‖orbitFactors t S p‖ := by
  let d (p : S × ℤ) : ℝ := 1 - ‖orbitFactors t S p‖
  have hd : 0 ≤ d := fun p ↦ sub_nonneg.mpr (orbitFactors_disk ht hS p).le
  change Summable d
  apply (summable_prod_of_nonneg hd).mpr
  constructor
  · intro p
    change Summable (fun (k : ℤ) ↦ 1 - ‖phi t ((p : ℂ) + (k : ℂ))‖)
    exact orbit_summable ht (hS _ p.property)
  · exact Summable.of_finite

private theorem orbit_product_periodic {t : ℝ} (ht : 0 < t) {S : Finset ℂ}
    (hS : ∀ p ∈ S, p ∈ strip t) (w : ℂ) (hw : w ∈ strip t) :
    ‖blaschkeProduct (orbitFactors t S) (phi t (w+1))‖ =
      ‖blaschkeProduct (orbitFactors t S) (phi t w)‖ := by
  have ha := orbitFactors_disk ht hS
  have hs := orbitFactors_summable ht hS
  have hw' : w + 1 ∈ strip t := by simpa [strip] using hw
  have h₀ := blaschke_hasProd ha hs (factorRegion_disk ha (phi_disk ht hw))
  have h₁ := blaschke_hasProd ha hs (factorRegion_disk ha (phi_disk ht hw'))
  let e : S × ℤ ≃ S × ℤ := Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)
  apply hasProd_norm_reindex e h₁ h₀
  rintro ⟨p, k⟩
  exact orbit_factor_shift ht hS w hw p k

private theorem analytic_vanish_order {F : ℂ → ℂ} {w : ℂ}
    (hF : AnalyticAt ℂ F w) (hz : F w = 0) : 1 ≤ meromorphicOrderAt F w := by
  rw [hF.meromorphicOrderAt_eq]
  have ho := hF.analyticOrderAt_ne_zero.mpr hz
  revert ho
  cases analyticOrderAt F w with
  | top => simp
  | coe n =>
    simp only [ENat.toNat_coe, ENat.map_coe, ne_eq, Nat.cast_eq_zero] 
    intro hn
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)

private theorem cancel_order {P Q : ℂ → ℂ} {w : ℂ} (hP : AnalyticAt ℂ P w)
    (hQ : MeromorphicAt Q w) {N : ℕ} (hbound : ((-(N : ℤ) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt Q w) (hzero : meromorphicOrderAt Q w < 0 → P w = 0) :
    0 ≤ meromorphicOrderAt (fun x ↦ P x ^ N * Q x) w := by
  have he := meromorphicOrderAt_mul (hP.pow N).meromorphicAt hQ
  change 0 ≤ meromorphicOrderAt (P ^ N * Q) w
  rw [he, meromorphicOrderAt_pow hP.meromorphicAt]
  by_cases hn : 0 ≤ meromorphicOrderAt Q w
  · apply add_nonneg _ hn
    have hpos := hP.meromorphicOrderAt_nonneg
    generalize ha : meromorphicOrderAt P w = m at hpos ⊢
    cases m with
    | top =>
      by_cases hN : N = 0
      · subst N
        simp
      · rw [WithTop.mul_top (by exact_mod_cast hN)]
        exact le_top
    | coe k =>
      rw [← WithTop.coe_natCast, ← WithTop.coe_mul]
      exact WithTop.coe_le_coe.mpr (Int.mul_nonneg (Int.natCast_nonneg N) (WithTop.coe_le_coe.mp hpos))
  · have hpos := analytic_vanish_order hP (hzero (lt_of_not_ge hn))
    calc
      0 = (N : WithTop ℤ) + (((-(N : ℤ) : ℤ) : WithTop ℤ)) := by
        rw [← WithTop.coe_natCast, ← WithTop.coe_add]
        norm_num
      _ ≤ (N : WithTop ℤ) * meromorphicOrderAt P w + meromorphicOrderAt Q w := by
        apply add_le_add _ hbound
        generalize ha : meromorphicOrderAt P w = m at hpos ⊢
        cases m with
        | top =>
          by_cases hN : N = 0
          · subst N
            simp
          · rw [WithTop.mul_top (by exact_mod_cast hN)]
            exact le_top
        | coe k =>
          rw [← WithTop.coe_natCast, ← WithTop.coe_mul, WithTop.coe_le_coe]
          have hk : (1 : ℤ) ≤ k := WithTop.coe_le_coe.mp hpos
          simpa using mul_le_mul_of_nonneg_left hk (Int.natCast_nonneg N)

private theorem disk_mem {z : ℂ} : z ∈ Metric.ball (0 : ℂ) 1 ↔ ‖z‖ < 1 := by
  simp [Metric.mem_ball, dist_zero_right]

private theorem ne_ends {z : ℂ} (hz : ‖z‖ < 1) : z ≠ 1 ∧ z ≠ -1 := by
  constructor <;> rintro rfl <;> simp at hz

private def DiskRegular (F : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ F (Metric.ball 0 1) ∧
    (∀ z, boundary z → AnalyticAt ℂ F z) ∧
    ∃ M : ℝ, ∀ z, ‖z‖ < 1 → ‖F z‖ ≤ M

private structure StripCancellation (t : ℝ) (Q : Fin 3 → ℂ → ℂ) where
  B : ℂ → ℂ
  F : Fin 3 → ℂ → ℂ
  regularB : DiskRegular B
  innerB : ∀ z, boundary z → ‖B z‖ = 1
  product : IsInfiniteBlaschke (fun z : Disk ↦ (z : ℂ) * B z ^ 2)
  regularF : ∀ j, DiskRegular (F j)
  boundaryF : ∀ j z, boundary z → F j z = B z * Q j (psi t z)
  localF : ∀ z, ‖z‖ < 1 → ∀ᶠ x in 𝓝[≠] z,
    B x ≠ 0 ∧ ∀ j, F j x = B x * Q j (psi t x)

set_option maxHeartbeats 1200000 in
private theorem strip_cancellation {t : ℝ} (ht : 0 < t) {Q : Fin 3 → ℂ → ℂ}
    (hm : ∀ j, Meromorphic (Q j)) (hp : ∀ j, Function.Periodic (Q j) 1)
    (he : ∀ j w, w ∈ edge t → AnalyticAt ℂ (Q j) w) :
    Nonempty (StripCancellation t Q) := by
  classical
  obtain ⟨S, hSn, hS, N, hN, hrep⟩ := finite_pole_representatives ht hm hp
  letI : Nonempty (↑S : Type) := by
    obtain ⟨p, hp⟩ := hSn
    exact ⟨⟨p, hp⟩⟩
  let a := orbitFactors t S
  have ha := orbitFactors_disk ht hS
  have hs := orbitFactors_summable ht hS
  have hR (z : ℂ) (hz : boundary z) : factorRegion a z := by
    have hh (p : S) := boundary_den_from_orbit ht (hS _ p.property) hz
    choose δ hδ hb using hh
    obtain ⟨q, _, hq⟩ := Finset.univ.exists_min_image δ Finset.univ_nonempty
    exact ⟨δ q, hδ q, fun p ↦ (hq p.1 (Finset.mem_univ _)).trans (hb p.1 p.2)⟩
  let B₀ := blaschkeProduct a
  let B (z : ℂ) := B₀ z ^ N
  have regB : DiskRegular B := by
    refine ⟨fun z hz ↦ (blaschke_analytic ha hs (factorRegion_disk ha (disk_mem.mp hz))).pow N,
      fun z hz ↦ (blaschke_analytic ha hs (hR z hz)).pow N, 1, fun z hz ↦ ?_⟩
    simpa [B, B₀, norm_pow] using pow_le_pow_left₀ (norm_nonneg _)
      (blaschke_norm_le ha hs hz) N
  have hInn (z : ℂ) (hz : boundary z) : ‖B z‖ = 1 := by
    change ‖blaschkeProduct (orbitFactors t S) z ^ N‖ = 1
    rw [norm_pow, blaschke_norm_eq ha hs hz.1 (hR z hz), one_pow]
  let P := B₀ ∘ phi t
  have hP (w : ℂ) (hw : w ∈ closedStrip t) : AnalyticAt ℂ P w := by
    have hh : factorRegion a (phi t w) := by
      rcases eq_or_lt_of_le hw.1 with h₀ | h₀
      · exact hR _ (phi_edge_boundary ht (.inl h₀.symm))
      · rcases eq_or_lt_of_le hw.2 with h₁ | h₁
        · exact hR _ (phi_edge_boundary ht (.inr h₁))
        · exact factorRegion_disk ha (phi_disk ht ⟨h₀, h₁⟩)
    exact (blaschke_analytic ha hs hh).comp (phi_continuous_closed ht hw)
  let R (j : Fin 3) (w : ℂ) := P w ^ N * Q j w
  have hRm (j : Fin 3) : MeromorphicOn (R j) (closedStrip t) :=
    fun w hw ↦ ((hP w hw).pow N).meromorphicAt.mul (hm j w)
  let G (j : Fin 3) := toMeromorphicNFOn (R j) (closedStrip t)
  have hGe (j : Fin 3) (w : ℂ) (hw : w ∈ closedStrip t) :
      G j =ᶠ[𝓝[≠] w] R j := (hRm j).toMeromorphicNFOn_eq_self_on_nhdsNE hw
  have hGa (j : Fin 3) (w : ℂ) (hw : w ∈ closedStrip t) : AnalyticAt ℂ (G j) w := by
    apply (meromorphicNFOn_toMeromorphicNFOn (R j) (closedStrip t) hw).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [meromorphicOrderAt_toMeromorphicNFOn (hRm j) hw]
    by_cases hneg : meromorphicOrderAt (Q j) w < 0
    · have hwe : w ∉ edge t := by
        intro hw'
        exact (not_lt_of_ge (he j w hw').meromorphicOrderAt_nonneg) hneg
      have hws : w ∈ strip t := ⟨lt_of_le_of_ne hw.1 (fun h ↦ hwe (.inl h.symm)),
        lt_of_le_of_ne hw.2 (fun h ↦ hwe (.inr h))⟩
      obtain ⟨p, hps, k, hk, hl⟩ := hrep j w hws hneg
      apply cancel_order (hP w hw) (hm j w) hl
      intro _
      have hap : a (⟨p, hps⟩, k) = phi t w := congrArg (phi t) hk
      have haZ := phi_disk ht hws
      apply (blaschke_hasProd ha hs (factorRegion_disk ha haZ)).unique
      apply hasProd_zero_of_exists_eq_zero
      exact ⟨(⟨p, hps⟩, k), (factor_zero_iff (factor_den_ne (ha _) haZ.le)).mpr hap.symm⟩
    · exact cancel_order (hP w hw) (hm j w)
        (le_trans (by exact_mod_cast (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg N)))
          (le_of_not_gt hneg)) (fun h ↦ (hneg h).elim)
  have hGc (j : Fin 3) (w : ℂ) (hw : w ∈ edge t) : G j w = R j w := by
    have hw' : w ∈ closedStrip t := by
      rcases hw with h | h <;> exact ⟨by linarith, by linarith⟩
    have hra := ((hP w hw').pow N).mul (he j w hw)
    exact (((hGa j w hw').continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      hra.continuousAt).mp (hGe j w hw')).eq_of_nhds
  have hper (j : Fin 3) (w : ℂ) (hw : w ∈ strip t) : ‖G j (w+1)‖ = ‖G j w‖ := by
    have hcl {v : ℂ} (hv : v ∈ strip t) : v ∈ closedStrip t := ⟨hv.1.le, hv.2.le⟩
    have hw' : w+1 ∈ strip t := by simpa [strip] using hw
    have hshift : Tendsto (fun x : ℂ ↦ x + 1) (𝓝[≠] w) (𝓝[≠] (w+1)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨
        (show ContinuousAt (fun x : ℂ ↦ x + 1) w by fun_prop).tendsto.mono_left
          nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin (s := ({w} : Set ℂ)ᶜ)] with x hx
      exact fun he ↦ hx (add_right_cancel (show x + 1 = w + 1 from he))
    have ho : IsOpen (strip t) := (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
    have hv : ∀ᶠ v : ℂ in 𝓝 w, v ∈ strip t := ho.mem_nhds hw
    have hEv : (fun v ↦ ‖G j (v+1)‖) =ᶠ[𝓝[≠] w] (fun v ↦ ‖G j v‖) := by
      filter_upwards [(hGe j (w+1) (hcl hw')).comp_tendsto hshift, hGe j w (hcl hw),
        hv.filter_mono nhdsWithin_le_nhds] with v hv₁ hv₀ hvS
      change G j (v+1) = R j (v+1) at hv₁
      change G j v = R j v at hv₀
      change ‖G j (v+1)‖ = ‖G j v‖
      rw [hv₁, hv₀]
      simp only [R, P, Function.comp_apply, norm_mul, norm_pow, hp j v]
      rw [orbit_product_periodic ht hS v hvS]
    have h₁a : ContinuousAt (G j) ((fun v : ℂ ↦ v + 1) w) :=
      (hGa j (w+1) (hcl hw')).continuousAt
    have hcadd : ContinuousAt (fun v : ℂ ↦ v + 1) w := by fun_prop
    have h₁ : ContinuousAt (fun v ↦ ‖G j (v+1)‖) w := (ContinuousAt.comp (f := fun v : ℂ ↦ v + 1) (g := G j) h₁a hcadd).norm
    have h₀ := (hGa j w (hcl hw)).continuousAt.norm
    exact ((h₁.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE h₀).mp hEv).eq_of_nhds
  let F (j : Fin 3) := G j ∘ psi t
  refine ⟨⟨B, F, regB, hInn, blaschke_symbol_pow ha hs hN, ?_, ?_, ?_⟩⟩
  · intro j
    have hh (z : ℂ) (hz : ‖z‖ < 1) : psi t z ∈ closedStrip t :=
      ⟨(psi_interior ht hz).1.le, (psi_interior ht hz).2.le⟩
    refine ⟨fun z hz ↦ (hGa j _ (hh z (disk_mem.mp hz))).comp
        (psi_analytic (disk_mem.mp hz).le (ne_ends (disk_mem.mp hz)).1 (ne_ends (disk_mem.mp hz)).2),
      fun z hz ↦ ?_, ?_⟩
    · have hw : psi t z ∈ closedStrip t := by
        rcases psi_boundary hz with h | h <;> exact ⟨by linarith, by linarith⟩
      exact (hGa j _ hw).comp (psi_analytic hz.1.le hz.2.1 hz.2.2)
    · have hcomp : IsCompact ((fun w ↦ ‖G j w‖) '' fundamental t) :=
        (fundamental_compact t).image_of_continuousOn fun w hw ↦
          (hGa j w hw.2).continuousAt.norm.continuousWithinAt
      obtain ⟨M, hM⟩ := hcomp.bddAbove
      let L (w : ℂ) := if w ∈ strip t then ‖G j w‖ else 0
      have hL : Function.Periodic L 1 := by
        intro w
        have hiff : w+1 ∈ strip t ↔ w ∈ strip t := by simp [strip]
        by_cases hw : w ∈ strip t
        · simp [L, hw, hiff.mpr hw, hper j w hw]
        · simp [L, hw, hiff.not.mpr hw]
      refine ⟨M, fun z hz ↦ ?_⟩
      obtain ⟨p, hpf, k, hk⟩ := fundamental_rep (hh z hz)
      have hps : p ∈ strip t := by
        have h := psi_interior ht hz
        rw [← hk] at h
        simpa [strip] using h
      have hEq := hL.int_mul k p
      rw [mul_one, hk] at hEq
      have hpz : ‖G j (psi t z)‖ = ‖G j p‖ := by
        simpa only [L, if_pos hps, if_pos (psi_interior ht hz)] using hEq
      change ‖G j (psi t z)‖ ≤ M
      rw [hpz]
      exact hM ⟨p, hpf, rfl⟩
  · intro j z hz
    change G j (psi t z) = _
    rw [hGc j _ (psi_boundary hz)]
    simp only [R, P, Function.comp_apply, phi_psi ht hz.2.1 hz.2.2, B]
  · intro z hz
    have hpsi := psi_tendsto_punctured ht hz
    have hsv := psi_interior ht hz
    have hGo (j : Fin 3) : ∀ᶠ x in 𝓝[≠] z, G j (psi t x) = R j (psi t x) :=
      (hGe j _ ⟨hsv.1.le, hsv.2.le⟩).comp_tendsto hpsi
    have hD : ∀ᶠ x : ℂ in 𝓝 z, ‖x‖ < 1 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hz
    filter_upwards [blaschke_eventually_ne_zero ha hs hz, eventually_all.mpr hGo,
      hD.filter_mono nhdsWithin_le_nhds] with x hx hx' hxd
    refine ⟨pow_ne_zero _ hx, fun j ↦ ?_⟩
    change G j (psi t x) = _
    rw [hx' j]
    simp only [R, P, Function.comp_apply, phi_psi ht (ne_ends hxd).1 (ne_ends hxd).2, B]

section

open MeasureTheory
open scoped ENNReal

private abbrev Torus := AddCircle (1 : ℝ)
private abbrev torusMeasure : Measure Torus := AddCircle.haarAddCircle
private abbrev TorusL2 := Lp ℂ 2 torusMeasure
private abbrev torusBasis : HilbertBasis ℤ ℂ TorusL2 := fourierBasis

private def circlePoint (x : Torus) : ℂ := fourier 1 x

private theorem circlePoint_norm (x : Torus) : ‖circlePoint x‖ = 1 := by
  rw [circlePoint, fourier_one]
  exact (AddCircle.toCircle x).norm_coe

private theorem circlePoint_continuous : Continuous circlePoint :=
  (fourier (T := (1 : ℝ)) 1).continuous

private theorem circlePoint_pow (x : Torus) (n : ℕ) :
    circlePoint x ^ n = fourier (n : ℤ) x := by
  induction n with
  | zero => simp [fourier_zero]
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, fourier_add]; rfl

private theorem circlePoint_boundary : ∀ᵐ x ∂torusMeasure, boundary (circlePoint x) := by
  have hinj : Function.Injective circlePoint := by
    intro x y h
    rw [circlePoint, fourier_one, circlePoint, fourier_one] at h
    exact (AddCircle.injective_toCircle (by norm_num : (1 : ℝ) ≠ 0)) (Subtype.ext h)
  have hsingle (y : Torus) : torusMeasure {y} = torusMeasure {0} := by
    have hp : (fun x : Torus ↦ -y + x) ⁻¹' ({0} : Set Torus) = {y} := by
      ext x
      simp [neg_add_eq_sub, sub_eq_zero]
    rw [← hp]
    exact measure_preimage_add torusMeasure (-y) {0}
  have hzero : torusMeasure ({0} : Set Torus) = 0 := by
    letI : Infinite (Ico (0 : ℝ) (0 + 1)) := Ico.infinite (by norm_num)
    letI : Infinite Torus := Infinite.of_injective _ (AddCircle.equivIco (1 : ℝ) 0).symm.injective
    by_contra h
    have htop := (Set.infinite_univ : (univ : Set Torus).Infinite).meas_eq_top
      (μ := torusMeasure) ⟨_, h, fun y _ ↦ (hsingle y).ge⟩
    simpa using htop
  have hne (c : ℂ) : ∀ᵐ x ∂torusMeasure, circlePoint x ≠ c := by
    by_cases hc : ∃ x, circlePoint x = c
    · obtain ⟨x, rfl⟩ := hc
      have hh : ∀ᵐ y ∂torusMeasure, y ≠ x := by simp [ae_iff, hsingle, hzero]
      filter_upwards [hh] with y hy
      exact fun h ↦ hy (hinj h)
    · exact Eventually.of_forall fun x hx ↦ hc ⟨x, hx⟩
  filter_upwards [hne 1, hne (-1)] with x h₁ h₂
  exact ⟨circlePoint_norm x, h₁, h₂⟩

private def extendCoeffs (a : ℕ → ℂ) : ℤ → ℂ
  | .ofNat n => a n
  | .negSucc _ => 0

private theorem extendCoeffs_nat (a : ℕ → ℂ) (n : ℕ) : extendCoeffs a (n : ℤ) = a n := rfl

private theorem not_range_intCast {i : ℤ} (hi : i ∉ range ((↑) : ℕ → ℤ)) :
    ∃ n, i = Int.negSucc n := by
  cases i with
  | ofNat n => exact (hi ⟨n, rfl⟩).elim
  | negSucc n => exact ⟨n, rfl⟩

private theorem hasSum_nonnegativeIndices {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℤ → E} {a : E} (hf : ∀ i ∉ range ((↑) : ℕ → ℤ), f i = 0) :
    HasSum f a ↔ HasSum (fun n : ℕ ↦ f (n : ℤ)) a :=
  (Nat.cast_injective (R := ℤ)).hasSum_iff hf |>.symm

private theorem memℓp_extendCoeffs (f : Hardy) : Memℓp (extendCoeffs f) 2 := by
  apply memℓp_gen
  have hs : Summable (fun n : ℕ ↦ ‖f n‖ ^ (2 : ℝ)) := by
    simpa using (lp.memℓp f).summable (by norm_num)
  have h0 : ∀ i ∉ range ((↑) : ℕ → ℤ), ‖extendCoeffs f i‖ ^ (2 : ℝ) = 0 := by
    intro i hi
    obtain ⟨n, rfl⟩ := not_range_intCast hi
    simp [extendCoeffs]
  exact ((hasSum_nonnegativeIndices h0).mpr hs.hasSum).summable

private def intCoeffs (f : Hardy) : lp (fun _ : ℤ ↦ ℂ) 2 :=
  ⟨extendCoeffs f, memℓp_extendCoeffs f⟩

private def hardyCircle (f : Hardy) : TorusL2 := torusBasis.repr.symm (intCoeffs f)

private theorem hardyCircle_repr (f : Hardy) : torusBasis.repr (hardyCircle f) = intCoeffs f :=
  torusBasis.repr.apply_symm_apply _

private theorem hardyCircle_coeff (f : Hardy) (i : ℤ) :
    fourierCoeff (hardyCircle f) i = extendCoeffs f i := by
  rw [← fourierBasis_repr]
  change torusBasis.repr (hardyCircle f) i = _
  rw [hardyCircle_repr]
  rfl

private theorem hardyCircle_hasSum (f : Hardy) :
    HasSum (fun n : ℕ ↦ f n • torusBasis (n : ℤ)) (hardyCircle f) := by
  have h := torusBasis.hasSum_repr (hardyCircle f)
  rw [hardyCircle_repr] at h
  apply (hasSum_nonnegativeIndices (f := fun i ↦ intCoeffs f i • torusBasis i) ?_).mp h
  intro i hi
  obtain ⟨n, rfl⟩ := not_range_intCast hi
  change (0 : ℂ) • _ = 0
  exact zero_smul _ _

private theorem hardyCircle_ae_series (f : Hardy) (hf : Summable fun n : ℕ ↦ ‖f n‖) :
    ∀ᵐ x ∂torusMeasure, HasSum (fun n : ℕ ↦ f n * circlePoint x ^ n) (hardyCircle f x) := by
  let a (n : ℕ) := f n • torusBasis (n : ℤ)
  have ha : Summable (fun n ↦ ‖a n‖) := by
    change Summable (fun n : ℕ ↦ ‖f n • torusBasis (n : ℤ)‖)
    simpa only [norm_smul, torusBasis.orthonormal.norm_eq_one, mul_one] using hf
  have hs := Lp.hasSum_coeFn_tsum (f := a) (tsum_enorm_ne_top_iff_summable_norm.mpr ha)
  rw [(hardyCircle_hasSum f).tsum_eq] at hs
  have hrep : ∀ᵐ x ∂torusMeasure, ∀ n : ℕ, a n x = f n * circlePoint x ^ n := by
    rw [ae_all_iff]
    intro n
    filter_upwards [Lp.coeFn_smul (f n) (torusBasis (n : ℤ)),
      coeFn_fourierLp (T := (1 : ℝ)) 2 (n : ℤ)] with x hx hx'
    change (f n • torusBasis (n : ℤ)) x = _
    rw [hx, Pi.smul_apply, smul_eq_mul, coe_fourierBasis, hx', circlePoint_pow]
  filter_upwards [hs, hrep] with x hx hax
  simpa only [hax] using hx

private theorem hardyCircle_inner (f g : Hardy) :
    inner ℂ (hardyCircle f) (hardyCircle g) = inner ℂ f g := by
  rw [← torusBasis.repr.inner_map_map, hardyCircle_repr, hardyCircle_repr]
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  symm
  apply (Nat.cast_injective (R := ℤ)).tsum_eq (f := fun i ↦ inner ℂ (intCoeffs f i) (intCoeffs g i))
  intro i hi
  by_contra hn
  obtain ⟨n, rfl⟩ := not_range_intCast hn
  apply hi
  change inner ℂ (0 : ℂ) (0 : ℂ) = 0
  exact inner_zero_left _

private def radial (n : ℕ) : ℝ := n / (n + 1)

private theorem radial_nonneg (n : ℕ) : 0 ≤ radial n := by unfold radial; positivity

private theorem radial_lt_one (n : ℕ) : radial n < 1 := by
  unfold radial
  rw [div_lt_one (by positivity)]
  linarith

private theorem radial_tendsto : Tendsto radial atTop (𝓝 1) :=
  tendsto_natCast_div_add_atTop 1

private def radialPoint (n : ℕ) (x : Torus) : Disk :=
  ⟨(radial n : ℂ) * circlePoint x, disk_mem.mpr (by
    rw [norm_mul, circlePoint_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (radial_nonneg n)]
    exact radial_lt_one n)⟩

private theorem radialPoint_tendsto (x : Torus) :
    Tendsto (fun n ↦ (radialPoint n x : ℂ)) atTop (𝓝 (circlePoint x)) := by
  simpa [radialPoint] using
    (Complex.continuous_ofReal.continuousAt.tendsto.comp radial_tendsto).mul
      (tendsto_const_nhds (x := circlePoint x))

private theorem radial_summable {a : ℕ → ℂ} {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (ha : Summable (fun k : ℕ ↦ a k * (s : ℂ) ^ k)) :
    Summable (fun k : ℕ ↦ ‖a k * (r : ℂ) ^ k‖) := by
  have hs : 0 < s := hr.trans_lt hrs
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ ha.tendsto_atTop_zero).exists_norm_le
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
    ((summable_geometric_of_lt_one (div_nonneg hr hs.le) ((div_lt_one hs).mpr hrs)).mul_left C)
  intro k
  have hk := hC _ (Set.mem_range_self k)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hs k)]
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.le] at hk
  calc
    ‖a k‖ * r ^ k * s ^ k = (‖a k‖ * s ^ k) * r ^ k := by ring
    _ ≤ C * r ^ k := mul_le_mul_of_nonneg_right hk (pow_nonneg hr _)

private def taylorCoeff (F : ℂ → ℂ) (k : ℕ) : ℂ :=
  (k.factorial : ℂ)⁻¹ * iteratedDeriv k F 0

private theorem taylor_hasSum {F : ℂ → ℂ} (hF : DiskRegular F) (z : Disk) :
    HasSum (fun k : ℕ ↦ taylorCoeff F k * (z : ℂ) ^ k) (F z) := by
  simpa [taylorCoeff, sub_zero, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    Complex.hasSum_taylorSeries_on_ball hF.1.differentiableOn z.property

private theorem radialF_continuous {F : ℂ → ℂ} (hF : DiskRegular F) (n : ℕ) :
    Continuous (fun x : Torus ↦ F (radialPoint n x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (hF.1 _ (radialPoint n x).property).continuousAt.comp
    (f := fun x : Torus ↦ (radialPoint n x : ℂ))
    (((continuous_const.mul circlePoint_continuous :
      Continuous (fun x ↦ (radial n : ℂ) * circlePoint x))).continuousAt)

private theorem radialF_limit {F : ℂ → ℂ} (hF : DiskRegular F) :
    ∀ᵐ x ∂torusMeasure, Tendsto (fun n ↦ F (radialPoint n x)) atTop (𝓝 (F (circlePoint x))) := by
  filter_upwards [circlePoint_boundary] with x hx
  exact (hF.2.1 _ hx).continuousAt.tendsto.comp (radialPoint_tendsto x)

private theorem regular_fourier_limit {F : ℂ → ℂ} (hF : DiskRegular F) (i : ℤ) :
    Tendsto (fun n ↦ fourierCoeff (fun x : Torus ↦ F (radialPoint n x)) i)
      atTop (𝓝 (fourierCoeff (F ∘ circlePoint) i)) := by
  obtain ⟨M, hM⟩ := hF.2.2
  unfold fourierCoeff
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun n ↦ ((fourier (-i)).continuous.smul (radialF_continuous hF n)).aestronglyMeasurable)
    (integrable_const M) (fun n ↦ Eventually.of_forall fun x ↦ ?_) ?_
  · rw [norm_smul, fourier_apply, (AddCircle.toCircle _).norm_coe, one_mul]
    exact hM _ (disk_mem.mp (radialPoint n x).property)
  · filter_upwards [radialF_limit hF] with x hx
    exact tendsto_const_nhds.smul hx

private theorem regular_circle_lp {F : ℂ → ℂ} (hF : DiskRegular F) :
    MemLp (F ∘ circlePoint) 2 torusMeasure := by
  obtain ⟨M, hM⟩ := hF.2.2
  have ht := radialF_limit hF
  apply MemLp.of_bound (p := 2)
    (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (radialF_continuous hF n).aestronglyMeasurable) ht) M
  filter_upwards [ht] with x hx
  exact le_of_tendsto hx.norm (Eventually.of_forall fun n ↦
    hM _ (disk_mem.mp (radialPoint n x).property))

private theorem regular_scaled_coeff {F : ℂ → ℂ} (hF : DiskRegular F) (n : ℕ) (i : ℤ) :
    fourierCoeff (fun x : Torus ↦ F (radialPoint n x)) i =
      extendCoeffs (fun k ↦ taylorCoeff F k * (radial n : ℂ) ^ k) i := by
  obtain ⟨s, hs, hs'⟩ := exists_between (radial_lt_one n)
  let z : Disk := ⟨(s : ℂ), disk_mem.mpr (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ((radial_nonneg n).trans_lt hs)]
    exact hs')⟩
  have ha := radial_summable (radial_nonneg n) hs (taylor_hasSum hF z).summable
  let f : Hardy := ⟨_, (show Memℓp (fun k ↦ taylorCoeff F k * (radial n : ℂ) ^ k) 1 from
    memℓp_gen (by simpa using ha)).of_exponent_ge (by norm_num)⟩
  have he : (hardyCircle f : Torus → ℂ) =ᵐ[torusMeasure] (fun x ↦ F (radialPoint n x)) := by
    filter_upwards [hardyCircle_ae_series f ha] with x hx
    apply hx.unique
    simpa [f, radialPoint, mul_pow, mul_assoc] using taylor_hasSum hF (radialPoint n x)
  rw [← fourierCoeff_congr_ae he, hardyCircle_coeff]

private theorem regular_fourier_coeff {F : ℂ → ℂ} (hF : DiskRegular F) (i : ℤ) :
    fourierCoeff (F ∘ circlePoint) i = extendCoeffs (taylorCoeff F) i := by
  apply tendsto_nhds_unique (regular_fourier_limit hF i)
  simp_rw [regular_scaled_coeff hF]
  cases i with
  | ofNat k =>
    change Tendsto (fun n ↦ taylorCoeff F k * (radial n : ℂ) ^ k) atTop (𝓝 (taylorCoeff F k))
    simpa using (tendsto_const_nhds (x := taylorCoeff F k)).mul
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp radial_tendsto).pow k)
  | negSucc k => exact tendsto_const_nhds

private theorem regular_has_hardy {F : ℂ → ℂ} (hF : DiskRegular F) :
    ∃ f : Hardy, (∀ z : Disk, hardyValue f z = F z) ∧
      (hardyCircle f : Torus → ℂ) =ᵐ[torusMeasure] F ∘ circlePoint := by
  let L := (regular_circle_lp hF).toLp (F ∘ circlePoint)
  have hL := (regular_circle_lp hF).coeFn_toLp
  have hc (i : ℤ) : torusBasis.repr L i = extendCoeffs (taylorCoeff F) i := by
    rw [fourierBasis_repr, fourierCoeff_congr_ae hL, regular_fourier_coeff hF]
  have hmem : Memℓp (fun n : ℕ ↦ torusBasis.repr L (n : ℤ)) 2 :=
    memℓp_gen (((torusBasis.repr L).property.summable (by norm_num)).comp_injective
      (Nat.cast_injective (R := ℤ)))
  let f : Hardy := ⟨_, hmem⟩
  have hf (n : ℕ) : f n = taylorCoeff F n := hc _
  refine ⟨f, fun z ↦ ?_, ?_⟩
  · simpa only [hardyValue, hf] using (taylor_hasSum hF z).tsum_eq
  · have he : hardyCircle f = L := by
      apply torusBasis.repr.injective
      rw [hardyCircle_repr]
      apply Subtype.ext
      funext i
      change extendCoeffs f i = torusBasis.repr L i
      rw [hc]
      cases i with
      | ofNat n => exact hf n
      | negSucc n => rfl
    rw [he]
    exact hL

private theorem radial_norm_pow (n k : ℕ) : ‖(radial n : ℂ) ^ k‖ ≤ 1 := by
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radial_nonneg n)]
  exact pow_le_one₀ (radial_nonneg n) (radial_lt_one n).le

private theorem scaled_mem (g : Hardy) (n : ℕ) :
    Memℓp (fun k : ℕ ↦ g k * (radial n : ℂ) ^ k) 2 := by
  apply (lp.memℓp g).norm.mono
  intro k
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (radial_norm_pow n k)

private def scaledHardy (g : Hardy) (n : ℕ) : Hardy := ⟨_, scaled_mem g n⟩

private theorem scaled_abs_summable (g : Hardy) (n : ℕ) :
    Summable (fun k : ℕ ↦ ‖scaledHardy g n k‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
    ((summable_geometric_of_lt_one (radial_nonneg n) (radial_lt_one n)).mul_left ‖g‖)
  intro k
  change ‖g k * (radial n : ℂ) ^ k‖ ≤ ‖g‖ * radial n ^ k
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radial_nonneg n)]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by norm_num) g k)
    (pow_nonneg (radial_nonneg n) _)

private theorem scale_eval (g : Hardy) :
    ∀ᵐ x ∂torusMeasure, ∀ n, hardyCircle (scaledHardy g n) x = hardyValue g (radialPoint n x) := by
  rw [ae_all_iff]
  intro n
  filter_upwards [hardyCircle_ae_series (scaledHardy g n) (scaled_abs_summable g n)] with x hx
  simpa [hardyValue, scaledHardy, radialPoint, mul_pow, mul_assoc] using hx.tsum_eq.symm

private theorem hardyCircle_sub (f g : Hardy) :
    hardyCircle (f - g) = hardyCircle f - hardyCircle g := by
  apply torusBasis.repr.injective
  rw [map_sub, hardyCircle_repr, hardyCircle_repr, hardyCircle_repr]
  apply Subtype.ext
  funext i
  cases i with
  | ofNat k => rfl
  | negSucc k => change (0 : ℂ) = 0 - 0; simp

private theorem hardyCircle_norm (f : Hardy) : ‖hardyCircle f‖ = ‖f‖ := by
  have h : ‖hardyCircle f‖ ^ 2 = ‖f‖ ^ 2 := by
    simp only [@norm_sq_eq_re_inner ℂ, hardyCircle_inner]
  nlinarith [norm_nonneg (hardyCircle f), norm_nonneg f]

private theorem scaled_hardy_tendsto (g : Hardy) :
    Tendsto (scaledHardy g) atTop (𝓝 g) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hd := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun n (k : ℕ) ↦ ‖scaledHardy g n k - g k‖ ^ 2) (g := fun _ ↦ (0 : ℝ))
    (bound := fun k ↦ 4 * ‖g k‖ ^ 2)
    ((show Summable (fun k : ℕ ↦ ‖g k‖ ^ 2) by
      simpa using (lp.memℓp g).summable (by norm_num)).mul_left 4) ?_ ?_
  · have hs (n : ℕ) : ‖scaledHardy g n - g‖ ^ 2 = ∑' k : ℕ, ‖scaledHardy g n k - g k‖ ^ 2 := by
      simpa [lp.coeFn_sub, Pi.sub_apply] using lp.norm_rpow_eq_tsum
        (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (scaledHardy g n - g)
    simpa only [← hs, Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, tsum_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hd
  · intro k
    have h := (tendsto_const_nhds (x := g k)).mul
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp radial_tendsto).pow k)
    have h' : Tendsto (fun n ↦ scaledHardy g n k) atTop (𝓝 (g k)) := by simpa [scaledHardy] using h
    simpa using (h'.sub (tendsto_const_nhds (x := g k))).norm.pow 2
  · exact Eventually.of_forall fun n k ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hs : ‖scaledHardy g n k‖ ≤ ‖g k‖ := by
        change ‖g k * (radial n : ℂ) ^ k‖ ≤ _
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (radial_norm_pow n k)
      calc
        ‖scaledHardy g n k - g k‖ ^ 2 ≤ (‖g k‖ + ‖g k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sub_le (scaledHardy g n k) (g k)).trans (add_le_add hs le_rfl)) 2
        _ = _ := by ring

private theorem scaled_circle_tendsto (g : Hardy) :
    Tendsto (fun n ↦ hardyCircle (scaledHardy g n)) atTop (𝓝 (hardyCircle g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [← hardyCircle_sub, hardyCircle_norm]
  exact tendsto_iff_norm_sub_tendsto_zero.mp (scaled_hardy_tendsto g)

private theorem hardyCircle_mul_regular {u : ℂ → ℂ} (hu : DiskRegular u) {v g : Hardy}
    (hv : hardyValue v = (fun z : Disk ↦ u z) * hardyValue g) :
    (hardyCircle v : Torus → ℂ) =ᵐ[torusMeasure]
      fun x ↦ u (circlePoint x) * hardyCircle g x := by
  obtain ⟨s, hs, hvs⟩ := (tendstoInMeasure_of_tendsto_Lp (scaled_circle_tendsto v)).exists_seq_tendsto_ae
  obtain ⟨t, ht, hgt⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((scaled_circle_tendsto g).comp hs.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hvs, hgt, scale_eval v, scale_eval g, radialF_limit hu] with x hvx hgx hve hge hux
  have h₁ := hvx.comp ht.tendsto_atTop
  have h₂ := (hux.comp (hs.tendsto_atTop.comp ht.tendsto_atTop)).mul hgx
  apply tendsto_nhds_unique h₁
  convert h₂ using 1
  funext n
  change hardyCircle (scaledHardy v (s (t n))) x =
    u (radialPoint (s (t n)) x) * hardyCircle (scaledHardy g (s (t n))) x
  rw [hve, hge]
  exact congrFun hv _

private theorem fourierCoeff_star (L : TorusL2) (i : ℤ) :
    fourierCoeff (star L : TorusL2) i = star (fourierCoeff L (-i)) := by
  simp only [fourierCoeff, neg_neg, smul_eq_mul]
  change _ = starRingEnd ℂ (∫ x : Torus, fourier i x * L x ∂torusMeasure)
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star L] with x hx
  rw [hx, Pi.star_apply, fourier_neg, map_mul]
  rfl

private theorem hardyCircle_inner_star (g j : Hardy) (hj : j 0 = 0) :
    inner ℂ (hardyCircle g) (star (hardyCircle j)) = 0 := by
  rw [← torusBasis.repr.inner_map_map, lp.inner_eq_tsum]
  trans ∑' _ : ℤ, (0 : ℂ)
  swap
  · simp
  apply tsum_congr
  intro i
  rw [hardyCircle_repr, fourierBasis_repr, fourierCoeff_star, hardyCircle_coeff]
  cases i with
  | ofNat n =>
    cases n with
    | zero => simp [extendCoeffs, hj]
    | succ n => change inner ℂ (g (n + 1)) (star (0 : ℂ)) = 0; simp
  | negSucc n => exact inner_zero_left _

private theorem multiplication_z_regular {F : ℂ → ℂ} (hF : DiskRegular F) :
    DiskRegular (fun z ↦ z * F z) := by
  obtain ⟨ha, hb, M, hM⟩ := hF
  refine ⟨fun z hz ↦ analyticAt_id.mul (ha z hz), fun z hz ↦ analyticAt_id.mul (hb z hz), M,
    fun z hz ↦ ?_⟩
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz.le).trans (hM z hz)

private theorem hardyValue_zero (f : Hardy) :
    hardyValue f ⟨0, disk_mem.mpr (by simp)⟩ = f 0 := by
  rw [hardyValue, tsum_eq_single 0]
  · simp
  · intro n hn
    change f n * (0 : ℂ) ^ n = 0
    rw [zero_pow hn, mul_zero]

private theorem hardy_model_of_boundary {u F : ℂ → ℂ}
    (hu : DiskRegular u) (hF : DiskRegular F)
    (hb : ∀ z, boundary z → u z * star (F z) = z * F z) :
    ∃ f : Hardy, (∀ z : Disk, hardyValue f z = F z) ∧
      InModelSpace (fun z : Disk ↦ u z) f := by
  obtain ⟨f, hfe, hfc⟩ := regular_has_hardy hF
  obtain ⟨j, hje, hjc⟩ := regular_has_hardy (multiplication_z_regular hF)
  have hj : j 0 = 0 := by
    rw [← hardyValue_zero, hje]
    exact zero_mul _
  refine ⟨f, hfe, fun v ⟨g, hv⟩ ↦ ?_⟩
  have hvc := hardyCircle_mul_regular hu hv
  rw [← hardyCircle_inner v f, ← hardyCircle_inner_star g j hj]
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hvc, hfc, hjc, Lp.coeFn_star (hardyCircle j), circlePoint_boundary]
    with x hvx hfx hjx hstar hx
  simp only [RCLike.inner_apply', hvx, hfx, hstar, Pi.star_apply, hjx, Function.comp_apply]
  have he : F (circlePoint x) * star (u (circlePoint x)) =
      star (circlePoint x * F (circlePoint x)) := calc
    _ = star (u (circlePoint x) * star (F (circlePoint x))) := by rw [star_mul, star_star]
    _ = _ := congrArg star (hb (circlePoint x) hx)
  change star (u (circlePoint x) * hardyCircle g x) * F (circlePoint x) =
    star (hardyCircle g x) * star (circlePoint x * F (circlePoint x))
  calc
    _ = star (hardyCircle g x) * (F (circlePoint x) * star (u (circlePoint x))) := by
      rw [star_mul]
      ring
    _ = _ := congrArg (star (hardyCircle g x) * ·) he

end

private theorem hardy_summable (f : Hardy) (z : Disk) :
    Summable (fun k : ℕ ↦ f k * (z : ℂ) ^ k) := by
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg (z : ℂ)) (disk_mem.mp z.property)).mul_left ‖f‖)
  intro k
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by norm_num) f k) (by positivity)

private def hardyEval (z : Disk) : Hardy →ₗ[ℂ] ℂ where
  toFun f := hardyValue f z
  map_add' f g := by
    simp only [hardyValue, lp.coeFn_add, Pi.add_apply, add_mul]
    exact (hardy_summable f z).tsum_add (hardy_summable g z)
  map_smul' c f := by
    simp only [hardyValue, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
      RingHom.id_apply, tsum_mul_left]

private theorem diskRegular_symbol {B : ℂ → ℂ} (hB : DiskRegular B) :
    DiskRegular (fun z ↦ z * B z ^ 2) := by
  obtain ⟨hi, hb, M, hM⟩ := hB
  refine ⟨fun z hz ↦ analyticAt_id.mul ((hi z hz).pow 2),
    fun z hz ↦ analyticAt_id.mul ((hb z hz).pow 2), M ^ 2, ?_⟩
  intro z hz
  have hm := hM z hz
  rw [norm_mul, norm_pow]
  calc
    ‖z‖ * ‖B z‖ ^ 2 ≤ 1 * ‖B z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hz.le (by positivity)
    _ ≤ M ^ 2 := by rw [one_mul]; gcongr

private theorem cancellation_cubic (C : StripCancellation rho.im stripTriple)
    (z : ℂ) (hz : ‖z‖ < 1) :
    C.F 0 z ^ 3 + C.F 1 z ^ 3 = C.F 2 z ^ 3 := by
  have ha (j : Fin 3) := ((C.regularF j).1 z (disk_mem.mpr hz)).continuousAt
  have hc : (fun x ↦ C.F 0 x ^ 3 + C.F 1 x ^ 3) =ᶠ[𝓝[≠] z]
      (fun x ↦ C.F 2 x ^ 3) := by
    filter_upwards [C.localF z hz] with x hx
    simp only [hx.2, mul_pow, ← mul_add, stripTriple_cubic]
  exact (((ha 0).pow 3 |>.add ((ha 1).pow 3)).eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    ((ha 2).pow 3)).mp hc |>.eq_of_nhds

private theorem cancellation_pair (C : StripCancellation rho.im stripTriple) (s t : ℂ)
    (h : ∀ z, ‖z‖ < 1 → s * C.F 0 z + t * C.F 2 z = 0) : s = 0 ∧ t = 0 := by
  have hz0 : ‖(0 : ℂ)‖ < 1 := by simp
  have he := eventually_nhdsWithin_iff.mp (C.localF 0 hz0)
  obtain ⟨V, hV, hVo, hV0⟩ := eventually_nhds_iff.mp he
  let W := (V ∩ Metric.ball (0 : ℂ) 1) \ ({0} : Set ℂ)
  have hWo : IsOpen W := (hVo.inter Metric.isOpen_ball).sdiff isClosed_singleton
  have hWn : W.Nonempty := by
    have hv : ∀ᶠ z : ℂ in 𝓝 0, z ∈ V := hVo.mem_nhds hV0
    have hb : ∀ᶠ z : ℂ in 𝓝 0, z ∈ Metric.ball (0 : ℂ) 1 :=
      Metric.isOpen_ball.mem_nhds (disk_mem.mpr hz0)
    have hw : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ∈ W := by
      filter_upwards [hv.filter_mono nhdsWithin_le_nhds, hb.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with z hz hz' hne
      exact ⟨⟨hz, hz'⟩, hne⟩
    exact hw.exists
  let U := strip rho.im ∩ phi rho.im ⁻¹' W
  have hUo : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    have hSo : IsOpen (strip rho.im) :=
      (isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)
    exact inter_mem (hSo.mem_nhds hw.1)
      ((phi_continuousAt rho_im_pos hw.1).preimage_mem_nhds (hWo.mem_nhds hw.2))
  have hUn : U.Nonempty := by
    obtain ⟨z, hz⟩ := hWn
    have hzn := disk_mem.mp hz.1.2
    have hends := ne_ends hzn
    refine ⟨psi rho.im z, psi_interior rho_im_pos hzn, ?_⟩
    change phi rho.im (psi rho.im z) ∈ W
    rwa [phi_psi rho_im_pos hends.1 hends.2]
  apply stripTriple_independent hUo hUn s t
  intro w hw
  let z := phi rho.im w
  have hz : z ∈ W := hw.2
  have hre := hV z hz.1.1 hz.2
  have hh := h z (disk_mem.mp hz.1.2)
  rw [hre.2 0, hre.2 2, show psi rho.im z = w from psi_phi rho_im_pos hw.1] at hh
  apply (mul_eq_zero.mp _).resolve_left hre.1
  linear_combination hh

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_396492.main) := by
  intro H
  obtain ⟨C⟩ := strip_cancellation rho_im_pos stripTriple_meromorphic
    (fun j ↦ stripTriple_periodic j ⟨1, one_mem⟩)
    (fun j _ hw ↦ (stripTriple_edge j hw).1)
  let u : ℂ → ℂ := fun z ↦ z * C.B z ^ 2
  have hu := diskRegular_symbol C.regularB
  have model (j : Fin 3) :
      ∃ f : Hardy, (∀ z : Disk, hardyValue f z = C.F j z) ∧
        InModelSpace (fun z : Disk ↦ u z) f := by
    apply hardy_model_of_boundary hu (C.regularF j)
    intro z hz
    have hq := (stripTriple_edge j (psi_boundary hz)).2
    have hb : C.B z * star (C.B z) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, C.innerB z hz]
      norm_num
    rw [C.boundaryF j z hz, star_mul, hq]
    change z * C.B z ^ 2 * (stripTriple j (psi rho.im z) * star (C.B z)) =
      z * (C.B z * stripTriple j (psi rho.im z))
    linear_combination (z * C.B z * stripTriple j (psi rho.im z)) * hb
  obtain ⟨f, hf, hfm⟩ := model 0
  obtain ⟨g, hg, hgm⟩ := model 1
  obtain ⟨h, hh, hhm⟩ := model 2
  have hLI : LinearIndependent ℂ ![f, h] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    apply cancellation_pair C s t
    intro z hz
    let zd : Disk := ⟨z, disk_mem.mpr hz⟩
    have he := congrArg (hardyEval zd) hst
    change hardyEval zd (s • f + t • h) = hardyEval zd 0 at he
    simp only [map_add, map_smul, map_zero, smul_eq_mul] at he
    change s * hardyValue f zd + t * hardyValue h zd = 0 at he
    rwa [hf, hh] at he
  have hsubset : range ![f, h] ⊆ ({f, g, h} : Set Hardy) := by
    rintro _ ⟨j, rfl⟩
    fin_cases j <;> simp
  letI : FiniteDimensional ℂ (Submodule.span ℂ ({f, g, h} : Set Hardy)) :=
    FiniteDimensional.span_of_finite ℂ (by simp)
  have hdim := Submodule.finrank_mono (Submodule.span_mono (R := ℂ) hsubset)
  rw [finrank_span_eq_card hLI, Fintype.card_fin] at hdim
  apply H (fun z : Disk ↦ u z) C.product 3 (by omega) f g h hfm hgm hhm (by omega)
  intro z
  rw [hf, hg, hh]
  exact cancellation_cubic C z (disk_mem.mp z.property)
