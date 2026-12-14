import OMAReductions.R_mo_460021_R1

namespace OMA.P_mo_460021_R1_H2

open OMA.S_mo_460021 Real

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith [sq_nonneg (b - a)]

private lemma abs_le_of_sq_add_sq_le {x y R : ℝ} (hR : 0 ≤ R) (h : x ^ 2 + y ^ 2 ≤ R ^ 2) :
    |x| ≤ R := by
  rw [abs_le]
  have h1 : x ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg y]
  exact ⟨by nlinarith [sq_nonneg (x + R)], by nlinarith [sq_nonneg (R - x)]⟩

private lemma abs_snd_le_of_sq_add_sq_le {x y R : ℝ} (hR : 0 ≤ R) (h : x ^ 2 + y ^ 2 ≤ R ^ 2) :
    |y| ≤ R :=
  abs_le_of_sq_add_sq_le (y := x) hR (by linarith)

private lemma cos_two_mul_sin (x : ℝ) : cos (2 * x) = 1 - 2 * sin x ^ 2 := by
  have h1 : cos (2 * x) = cos x ^ 2 - sin x ^ 2 := by
    rw [show 2 * x = x + x by ring, cos_add]
    ring
  have h2 := cos_sq_add_sin_sq x
  linarith

private lemma cos_ge_one_sub_half_sq (x : ℝ) : 1 - x ^ 2 / 2 ≤ cos x := by
  have h1 : cos x = 1 - 2 * sin (x / 2) ^ 2 := by
    have := cos_two_mul_sin (x / 2)
    rwa [show 2 * (x / 2) = x by ring] at this
  have h2 : |sin (x / 2)| ≤ |x / 2| := abs_sin_le_abs
  have h3 : sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) h2
    simpa [sq, sq_abs] using this
  linarith

private lemma pi_div_two_lt : π / 2 < (8 : ℝ) / 5 := by
  have hs : (268 : ℝ) / 375 ≤ sin ((4 : ℝ) / 5) := by
    have h := sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ (4 : ℝ) / 5)
    linarith [show (4 : ℝ) / 5 - ((4 : ℝ) / 5) ^ 3 / 6 = (268 : ℝ) / 375 by norm_num]
  have hsq : ((268 : ℝ) / 375) ^ 2 ≤ sin ((4 : ℝ) / 5) ^ 2 := by
    have := mul_self_le_mul_self (by norm_num) hs
    simpa [sq] using this
  have hc : cos ((8 : ℝ) / 5) < 0 := by
    have h2 := cos_two_mul_sin ((4 : ℝ) / 5)
    rw [show 2 * ((4 : ℝ) / 5) = (8 : ℝ) / 5 by norm_num] at h2
    linarith [show 1 - 2 * ((268 : ℝ) / 375) ^ 2 < (0 : ℝ) by norm_num]
  by_contra hge
  push Not at hge
  have hcos := cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ (8 : ℝ) / 5)
    (by linarith [pi_pos] : π / 2 ≤ π) hge
  rw [cos_pi_div_two] at hcos
  linarith

private lemma cos_ub_step {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    cos (2 * u) ≤ 1 - 2 * (u - u ^ 3 / 6) ^ 2 := by
  have hu2 : u ^ 2 ≤ 1 := by
    have := mul_self_le_mul_self hu0 hu1
    simpa [sq] using this
  have hu3 : u ^ 3 ≤ u := by
    calc u ^ 3 = u * u ^ 2 := by ring
      _ ≤ u * 1 := mul_le_mul_of_nonneg_left hu2 hu0
      _ = u := mul_one u
  have hnn : 0 ≤ u - u ^ 3 / 6 := by linarith
  have hs : u - u ^ 3 / 6 ≤ sin u := sin_ge_sub_cube hu0
  have hsq : (u - u ^ 3 / 6) ^ 2 ≤ sin u ^ 2 := by
    have := mul_self_le_mul_self hnn hs
    simpa [sq] using this
  rw [cos_two_mul_sin]
  linarith

private lemma cos_quarter_ge : (968909 : ℝ) / 1000000 ≤ cos ((1 : ℝ) / 4) := by
  have hpi2 : (1 : ℝ) < π / 2 := by linarith [pi_gt_three]
  have hc64_hi : cos ((1 : ℝ) / 64) ≤ 1 - 2 * ((1 : ℝ) / 128 - ((1 : ℝ) / 128) ^ 3 / 6) ^ 2 := by
    rw [show ((1 : ℝ) / 64) = 2 * ((1 : ℝ) / 128) by norm_num]
    exact cos_ub_step (by norm_num) (by norm_num)
  have hc32_hi : cos ((1 : ℝ) / 32) ≤ 1 - 2 * ((1 : ℝ) / 64 - ((1 : ℝ) / 64) ^ 3 / 6) ^ 2 := by
    rw [show ((1 : ℝ) / 32) = 2 * ((1 : ℝ) / 64) by norm_num]
    exact cos_ub_step (by norm_num) (by norm_num)
  have hc16_hi : cos ((1 : ℝ) / 16) ≤ 1 - 2 * ((1 : ℝ) / 32 - ((1 : ℝ) / 32) ^ 3 / 6) ^ 2 := by
    rw [show ((1 : ℝ) / 16) = 2 * ((1 : ℝ) / 32) by norm_num]
    exact cos_ub_step (by norm_num) (by norm_num)
  have hc64_nn : 0 ≤ cos ((1 : ℝ) / 64) :=
    cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc32_nn : 0 ≤ cos ((1 : ℝ) / 32) :=
    cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc16_nn : 0 ≤ cos ((1 : ℝ) / 16) :=
    cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hs64_nn : 0 ≤ sin ((1 : ℝ) / 64) :=
    sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith)
  have hs64_hi : sin ((1 : ℝ) / 64) ≤ (1 : ℝ) / 64 := sin_le (by norm_num)
  have hs8_eq : sin ((1 : ℝ) / 8) =
      8 * sin ((1 : ℝ) / 64) * cos ((1 : ℝ) / 64) *
        cos ((1 : ℝ) / 32) * cos ((1 : ℝ) / 16) := by
    have e1 : sin ((1 : ℝ) / 8) = 2 * sin ((1 : ℝ) / 16) * cos ((1 : ℝ) / 16) := by
      rw [show ((1 : ℝ) / 8) = 2 * ((1 : ℝ) / 16) by norm_num, sin_two_mul]
    have e2 : sin ((1 : ℝ) / 16) = 2 * sin ((1 : ℝ) / 32) * cos ((1 : ℝ) / 32) := by
      rw [show ((1 : ℝ) / 16) = 2 * ((1 : ℝ) / 32) by norm_num, sin_two_mul]
    have e3 : sin ((1 : ℝ) / 32) = 2 * sin ((1 : ℝ) / 64) * cos ((1 : ℝ) / 64) := by
      rw [show ((1 : ℝ) / 32) = 2 * ((1 : ℝ) / 64) by norm_num, sin_two_mul]
    rw [e1, e2, e3]
    ring
  let B64 : ℝ := 1 - 2 * ((1 : ℝ) / 128 - ((1 : ℝ) / 128) ^ 3 / 6) ^ 2
  let B32 : ℝ := 1 - 2 * ((1 : ℝ) / 64 - ((1 : ℝ) / 64) ^ 3 / 6) ^ 2
  let B16 : ℝ := 1 - 2 * ((1 : ℝ) / 32 - ((1 : ℝ) / 32) ^ 3 / 6) ^ 2
  have hm1 : sin ((1 : ℝ) / 64) * cos ((1 : ℝ) / 64) ≤ ((1 : ℝ) / 64) * B64 :=
    mul_le_mul hs64_hi hc64_hi hc64_nn (by norm_num)
  have hm2 : sin ((1 : ℝ) / 64) * cos ((1 : ℝ) / 64) * cos ((1 : ℝ) / 32) ≤
      ((1 : ℝ) / 64) * B64 * B32 :=
    mul_le_mul hm1 hc32_hi hc32_nn (by dsimp only [B64]; norm_num)
  have hm3 : sin ((1 : ℝ) / 64) * cos ((1 : ℝ) / 64) *
      cos ((1 : ℝ) / 32) * cos ((1 : ℝ) / 16) ≤
      ((1 : ℝ) / 64) * B64 * B32 * B16 :=
    mul_le_mul hm2 hc16_hi hc16_nn (by dsimp only [B64, B32]; norm_num)
  have hs8_hi : sin ((1 : ℝ) / 8) ≤ 8 * (((1 : ℝ) / 64) * B64 * B32 * B16) := by
    rw [hs8_eq]
    linarith
  have hs8_nn : 0 ≤ sin ((1 : ℝ) / 8) :=
    sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith)
  have hs8_sq : sin ((1 : ℝ) / 8) ^ 2 ≤ (8 * (((1 : ℝ) / 64) * B64 * B32 * B16)) ^ 2 := by
    have := mul_self_le_mul_self hs8_nn hs8_hi
    simpa [sq] using this
  have hc4_eq : cos ((1 : ℝ) / 4) = 1 - 2 * sin ((1 : ℝ) / 8) ^ 2 := by
    rw [show ((1 : ℝ) / 4) = 2 * ((1 : ℝ) / 8) by norm_num, cos_two_mul_sin]
  rw [hc4_eq]
  have hnum : (968909 : ℝ) / 1000000 ≤
      1 - 2 * (8 * (((1 : ℝ) / 64) * B64 * B32 * B16)) ^ 2 := by
    dsimp only [B64, B32, B16]
    norm_num
  linarith

private lemma exists_ref_arc :
    ∃ B : CircularArc, Fits thinTriangle B ∧ (8081 : ℝ) / 1000 < length B := by
  let R_ref : ℝ := 8250000 / 510407
  let yc_ref : ℝ := -31973997 / 2041628
  let B : CircularArc :=
    ⟨(0, yc_ref), (0, 1), by norm_num, R_ref, by dsimp only [R_ref]; norm_num,
     1 / 4, ⟨by norm_num, by linarith [pi_gt_three]⟩⟩
  refine ⟨B, ?_, ?_⟩
  · intro u hu hb
    change cos ((1 : ℝ) / 4) ≤ 0 * u.1 + 1 * u.2 at hb
    have hu2_ge : (968909 : ℝ) / 1000000 ≤ u.2 := by linarith [cos_quarter_ge]
    have hs1 : u.1 + 4 * u.2 ≤ (2177 : ℝ) / 528 := by
      have hid : (u.1 + 4 * u.2) ^ 2 + (4 * u.1 - u.2) ^ 2 = 17 := by
        calc (u.1 + 4 * u.2) ^ 2 + (4 * u.1 - u.2) ^ 2
            = 17 * (u.1 ^ 2 + u.2 ^ 2) := by ring
          _ = 17 := by rw [hu, mul_one]
      have hsq : (u.1 + 4 * u.2) ^ 2 ≤ ((2177 : ℝ) / 528) ^ 2 := by
        linarith [sq_nonneg (4 * u.1 - u.2), show (17 : ℝ) ≤ ((2177 : ℝ) / 528) ^ 2 by norm_num]
      exact le_of_sq_le_sq_nonneg (by norm_num) hsq
    have hs2 : -u.1 + 4 * u.2 ≤ (2177 : ℝ) / 528 := by
      have hid : (-u.1 + 4 * u.2) ^ 2 + (4 * u.1 + u.2) ^ 2 = 17 := by
        calc (-u.1 + 4 * u.2) ^ 2 + (4 * u.1 + u.2) ^ 2
            = 17 * (u.1 ^ 2 + u.2 ^ 2) := by ring
          _ = 17 := by rw [hu, mul_one]
      have hsq : (-u.1 + 4 * u.2) ^ 2 ≤ ((2177 : ℝ) / 528) ^ 2 := by
        linarith [sq_nonneg (4 * u.1 + u.2), show (17 : ℝ) ≤ ((2177 : ℝ) / 528) ^ 2 by norm_num]
      exact le_of_sq_le_sq_nonneg (by norm_num) hsq
    change 0 ≤ yc_ref + R_ref * u.2 ∧
      (0 + R_ref * u.1) + 4 * (yc_ref + R_ref * u.2) ≤ 4 ∧
      -(0 + R_ref * u.1) + 4 * (yc_ref + R_ref * u.2) ≤ 4
    dsimp only [R_ref, yc_ref]
    exact ⟨by linarith, by linarith, by linarith⟩
  · change (8081 : ℝ) / 1000 < 2 * R_ref * (1 / 4)
    dsimp only [R_ref]
    norm_num

private lemma filled_cap_thin (A : CircularArc) (fits : Fits thinTriangle A)
    (s v : ℝ) (hs : cos A.a ≤ s) (hv : s ^ 2 + v ^ 2 ≤ 1) :
    thinTriangle (A.center.1 + A.r * (s * A.middle.1 - v * A.middle.2),
                  A.center.2 + A.r * (s * A.middle.2 + v * A.middle.1)) := by
  let h : ℝ := √(1 - s ^ 2)
  have hh : h ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by linarith [sq_nonneg v])
  have hh0 : 0 ≤ h := Real.sqrt_nonneg _
  have hvh : -h ≤ v ∧ v ≤ h := by
    have habs : |v| ≤ h := abs_le_of_sq_add_sq_le (y := 0) hh0 (by linarith)
    exact abs_le.mp habs
  have edge (t : ℝ) (ht : s ^ 2 + t ^ 2 = 1) :
      thinTriangle (A.center.1 + A.r * (s * A.middle.1 - t * A.middle.2),
                    A.center.2 + A.r * (s * A.middle.2 + t * A.middle.1)) := by
    let u : Point := (s * A.middle.1 - t * A.middle.2, s * A.middle.2 + t * A.middle.1)
    have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := by
      calc u.1 ^ 2 + u.2 ^ 2
          = (s ^ 2 + t ^ 2) * (A.middle.1 ^ 2 + A.middle.2 ^ 2) := by dsimp only [u]; ring
        _ = 1 := by rw [ht, A.unit, mul_one]
    have hd : A.middle.1 * u.1 + A.middle.2 * u.2 = s := by
      dsimp only [u]; linear_combination s * A.unit
    exact fits u hu (hd.symm ▸ hs)
  have he_pos := edge h (by linarith)
  have he_neg := edge (-h) (by linarith [show (-h) ^ 2 = h ^ 2 by ring])
  have hcomb (a₁ a₂ rhs : ℝ)
      (hp : a₁ * (A.center.1 + A.r * (s * A.middle.1 - h * A.middle.2)) +
            a₂ * (A.center.2 + A.r * (s * A.middle.2 + h * A.middle.1)) ≤ rhs)
      (hn : a₁ * (A.center.1 + A.r * (s * A.middle.1 - (-h) * A.middle.2)) +
            a₂ * (A.center.2 + A.r * (s * A.middle.2 + (-h) * A.middle.1)) ≤ rhs) :
      a₁ * (A.center.1 + A.r * (s * A.middle.1 - v * A.middle.2)) +
      a₂ * (A.center.2 + A.r * (s * A.middle.2 + v * A.middle.1)) ≤ rhs := by
    let b : ℝ := A.r * (-a₁ * A.middle.2 + a₂ * A.middle.1)
    by_cases hb : 0 ≤ b
    · have hm := mul_le_mul_of_nonneg_left hvh.2 hb
      dsimp only [b] at hm
      linarith
    · push Not at hb
      have hm := mul_le_mul_of_nonpos_left hvh.1 hb.le
      dsimp only [b] at hm
      linarith
  obtain ⟨hp0, hp1, hp2⟩ := he_pos
  obtain ⟨hn0, hn1, hn2⟩ := he_neg
  dsimp only [thinTriangle] at hp0 hp1 hp2 hn0 hn1 hn2 ⊢
  refine ⟨?_, ?_, ?_⟩
  · have := hcomb 0 (-1) 0 (by linarith) (by linarith)
    linarith
  · have := hcomb 1 4 4 (by linarith) (by linarith)
    linarith
  · have := hcomb (-1) 4 4 (by linarith) (by linarith)
    linarith

private lemma longest_thin_le_pi2 (A : CircularArc) (hA : Longest thinTriangle A) :
    A.a ≤ π / 2 := by
  obtain ⟨B_ref, hB_fits, hB_len⟩ := exists_ref_arc
  have hnot_pi : A.a ≠ π := by
    intro hπ
    have hy : -1 ≤ A.middle.2 ∧ A.middle.2 ≤ 1 :=
      abs_le.mp (abs_snd_le_of_sq_add_sq_le (by norm_num) (by rw [A.unit]; norm_num))
    have hi := hA.1 (0, 1) (by norm_num) (by simp [hπ]; linarith [hy.1])
    have lo := hA.1 (0, -1) (by norm_num) (by simp [hπ]; linarith [hy.2])
    obtain ⟨_, hi1, hi2⟩ := hi
    obtain ⟨lo0, _, _⟩ := lo
    dsimp only at hi1 hi2 lo0
    have hwidth : 2 * A.r ≤ 1 := by linarith
    have hl := hA.2 B_ref hB_fits
    change length B_ref ≤ 2 * A.r * A.a at hl
    rw [hπ] at hl
    have hpi_lt : π < (16 : ℝ) / 5 := by linarith [pi_div_two_lt]
    have h2r_pi : 2 * A.r * π ≤ 1 * π := mul_le_mul_of_nonneg_right hwidth pi_pos.le
    linarith
  by_contra hgt
  push Not at hgt
  have ha : A.a < π := lt_of_le_of_ne A.angle.2 hnot_pi
  let d : ℝ := (1 + cos A.a) / 2
  let b : ℝ := (1 - cos A.a) / 2
  have hsum : d + b = 1 := by dsimp only [d, b]; ring
  have hd : 0 ≤ d := by dsimp only [d]; linarith [neg_one_le_cos A.a]
  have hb : 0 < b := by
    have hx := strictAntiOn_cos (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_refl 0, pi_pos.le⟩)
      (show A.a ∈ Set.Icc 0 π from ⟨A.angle.1.le, A.angle.2⟩) A.angle.1
    dsimp only [b]; linarith [cos_zero]
  let B_disk : CircularArc :=
    ⟨(A.center.1 + A.r * d * A.middle.1, A.center.2 + A.r * d * A.middle.2),
     A.middle, A.unit, A.r * b, mul_pos A.pos hb, π, ⟨pi_pos, le_refl π⟩⟩
  have hf : Fits thinTriangle B_disk := by
    intro u hu _
    let x : ℝ := A.middle.1 * u.1 + A.middle.2 * u.2
    let y : ℝ := -A.middle.2 * u.1 + A.middle.1 * u.2
    have hxy : x ^ 2 + y ^ 2 = 1 := by
      calc x ^ 2 + y ^ 2
          = (A.middle.1 ^ 2 + A.middle.2 ^ 2) * (u.1 ^ 2 + u.2 ^ 2) := by
              dsimp only [x, y]; ring
        _ = 1 := by rw [A.unit, hu, mul_one]
    have hx_bd : -1 ≤ x ∧ x ≤ 1 :=
      abs_le.mp (abs_le_of_sq_add_sq_le (by norm_num) (by rw [hxy]; norm_num))
    have hs_ge : cos A.a ≤ d + b * x := by
      have hm := mul_le_mul_of_nonneg_left hx_bd.1 hb.le
      dsimp only [d, b] at hm ⊢
      linarith
    have hv_le : (d + b * x) ^ 2 + (b * y) ^ 2 ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left hx_bd.2 (mul_nonneg (by linarith : 0 ≤ 2 * d) hb.le)
      calc (d + b * x) ^ 2 + (b * y) ^ 2
          = d ^ 2 + (2 * d * b) * x + b ^ 2 * (x ^ 2 + y ^ 2) := by ring
        _ = d ^ 2 + (2 * d * b) * x + b ^ 2 := by rw [hxy, mul_one]
        _ ≤ d ^ 2 + (2 * d * b) * 1 + b ^ 2 := by linarith
        _ = (d + b) ^ 2 := by ring
        _ = 1 := by rw [hsum]; norm_num
    have hcap := filled_cap_thin A hA.1 (d + b * x) (b * y) hs_ge hv_le
    have hfirst : x * A.middle.1 - y * A.middle.2 = u.1 := by
      dsimp only [x, y]; linear_combination u.1 * A.unit
    have hsecond : x * A.middle.2 + y * A.middle.1 = u.2 := by
      dsimp only [x, y]; linear_combination u.2 * A.unit
    have hpt : (B_disk.center.1 + B_disk.r * u.1, B_disk.center.2 + B_disk.r * u.2) =
        (A.center.1 + A.r * ((d + b * x) * A.middle.1 - (b * y) * A.middle.2),
         A.center.2 + A.r * ((d + b * x) * A.middle.2 + (b * y) * A.middle.1)) := by
      apply Prod.ext
      · dsimp only [B_disk]; linear_combination A.r * b * hfirst.symm
      · dsimp only [B_disk]; linear_combination A.r * b * hsecond.symm
    change thinTriangle (B_disk.center.1 + B_disk.r * u.1, B_disk.center.2 + B_disk.r * u.2)
    rwa [hpt]
  have hstrict := mul_lt_sin (show 0 < A.a - π / 2 by linarith)
    (show A.a - π / 2 < π / 2 by linarith)
  rw [sin_sub, cos_pi_div_two, sin_pi_div_two, mul_zero, mul_one, zero_sub] at hstrict
  have hh : 2 * (A.a - π / 2) < -cos A.a * π := by
    rw [← div_lt_iff₀ pi_pos]
    calc 2 * (A.a - π / 2) / π = 2 / π * (A.a - π / 2) := by ring
      _ < -cos A.a := hstrict
  have hlonger : length A < length B_disk := by
    change 2 * A.r * A.a < 2 * (A.r * b) * π
    have hdiff_pos : 0 < 2 * b * π - 2 * A.a := by dsimp only [b]; linarith
    have hmul := mul_pos A.pos hdiff_pos
    linarith
  exact not_lt_of_ge (hA.2 B_disk hf) hlonger

private lemma endpoint_mem (A : CircularArc) (hA : Fits thinTriangle A) (sign : ℝ)
    (hsign : sign ^ 2 = 1) : thinTriangle (endpoints A sign) := by
  let u : Point := (cos A.a * A.middle.1 - (sign * sin A.a) * A.middle.2,
                    (sign * sin A.a) * A.middle.1 + cos A.a * A.middle.2)
  have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := by
    calc u.1 ^ 2 + u.2 ^ 2
        = (cos A.a ^ 2 + sign ^ 2 * sin A.a ^ 2) * (A.middle.1 ^ 2 + A.middle.2 ^ 2) := by
            dsimp only [u]; ring
      _ = 1 := by rw [hsign, one_mul, cos_sq_add_sin_sq, A.unit, mul_one]
  have hd : cos A.a ≤ A.middle.1 * u.1 + A.middle.2 * u.2 := by
    have : A.middle.1 * u.1 + A.middle.2 * u.2 = cos A.a := by
      dsimp only [u]; linear_combination cos A.a * A.unit
    linarith
  exact hA u hu hd

private lemma not_top_corner (A : CircularArc) (hA : Longest thinTriangle A)
    (sign : ℝ) (hsign : sign ^ 2 = 1) : endpoints A sign ≠ (0, 1) := by
  intro htop
  have ha_le_pi2 : A.a ≤ π / 2 := longest_thin_le_pi2 A hA
  have hp1 : thinTriangle (endpoints A 1) := endpoint_mem A hA.1 1 (by norm_num)
  have hp2 : thinTriangle (endpoints A (-1)) := endpoint_mem A hA.1 (-1) (by norm_num)
  have hdist_top (q : Point) (hq : thinTriangle q) : q.1 ^ 2 + (q.2 - 1) ^ 2 ≤ 17 := by
    obtain ⟨hq0, hq1, hq2⟩ := hq
    have hq2_le1 : q.2 ≤ 1 := by linarith
    have habs : |q.1| ≤ 4 * (1 - q.2) := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq1 : q.1 ^ 2 ≤ (4 * (1 - q.2)) ^ 2 := by
      have := mul_self_le_mul_self (abs_nonneg _) habs
      simpa [sq, sq_abs] using this
    have h1m_sq : (1 - q.2) ^ 2 ≤ 1 := by
      have hle : 1 - q.2 ≤ 1 := by linarith
      have hnn : 0 ≤ 1 - q.2 := by linarith
      have := mul_self_le_mul_self hnn hle
      simpa [sq] using this
    calc q.1 ^ 2 + (q.2 - 1) ^ 2
        ≤ (4 * (1 - q.2)) ^ 2 + (q.2 - 1) ^ 2 := by linarith
      _ = 17 * (1 - q.2) ^ 2 := by ring
      _ ≤ 17 * 1 := by linarith
      _ = 17 := mul_one 17
  have hchord_sq : ((endpoints A 1).1 - (endpoints A (-1)).1) ^ 2 +
      ((endpoints A 1).2 - (endpoints A (-1)).2) ^ 2 ≤ 17 := by
    rcases sq_eq_one_iff.mp hsign with rfl | rfl
    · rw [htop]
      have hd := hdist_top (endpoints A (-1)) hp2
      linarith [show (0 - (endpoints A (-1)).1) ^ 2 + (1 - (endpoints A (-1)).2) ^ 2 =
        (endpoints A (-1)).1 ^ 2 + ((endpoints A (-1)).2 - 1) ^ 2 by ring]
    · rw [htop]
      have hd := hdist_top (endpoints A 1) hp1
      dsimp only
      linarith [show ((endpoints A 1).1 - 0) ^ 2 = (endpoints A 1).1 ^ 2 by ring]
  have hdiff_eq : ((endpoints A 1).1 - (endpoints A (-1)).1) ^ 2 +
      ((endpoints A 1).2 - (endpoints A (-1)).2) ^ 2 = (2 * A.r * sin A.a) ^ 2 := by
    dsimp only [endpoints]
    linear_combination (2 * A.r * sin A.a) ^ 2 * A.unit
  rw [hdiff_eq] at hchord_sq
  have hchord_le : 2 * A.r * sin A.a ≤ (2177 : ℝ) / 528 :=
    le_of_sq_le_sq_nonneg (by norm_num)
      (le_trans hchord_sq (by norm_num : (17 : ℝ) ≤ ((2177 : ℝ) / 528) ^ 2))
  have hlen_le : length A ≤ 8 := by
    change 2 * A.r * A.a ≤ 8
    by_cases ha1 : A.a ≤ 1
    · have hsa : (5 : ℝ) / 6 * A.a ≤ sin A.a := by
        have h1 := sin_ge_sub_cube A.angle.1.le
        have h2 : A.a ^ 3 ≤ A.a := by
          have hsq : A.a ^ 2 ≤ 1 := by
            have := mul_self_le_mul_self A.angle.1.le ha1
            simpa [sq] using this
          calc A.a ^ 3 = A.a * A.a ^ 2 := by ring
            _ ≤ A.a * 1 := mul_le_mul_of_nonneg_left hsq A.angle.1.le
            _ = A.a := mul_one _
        linarith
      have hm := mul_le_mul_of_nonneg_left hsa (by linarith [A.pos] : 0 ≤ 2 * A.r)
      linarith
    · push Not at ha1
      have hsin1 : (5 : ℝ) / 6 ≤ sin 1 := by
        have h := sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 1)
        linarith
      have hsa : (5 : ℝ) / 6 ≤ sin A.a :=
        le_trans hsin1 (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) ha_le_pi2 ha1.le)
      have h2r : 2 * A.r * ((5 : ℝ) / 6) ≤ (2177 : ℝ) / 528 :=
        le_trans (mul_le_mul_of_nonneg_left hsa (by linarith [A.pos])) hchord_le
      have ha_hi : A.a ≤ (8 : ℝ) / 5 := le_trans ha_le_pi2 pi_div_two_lt.le
      have hm := mul_le_mul_of_nonneg_left ha_hi (by linarith [A.pos] : 0 ≤ 2 * A.r)
      linarith
  obtain ⟨B_ref, hB_fits, hB_len⟩ := exists_ref_arc
  have hmax := hA.2 B_ref hB_fits
  linarith

private lemma sin_poly_bound {a : ℝ} (ha0 : 0 < a) (hapi2 : a ≤ π / 2) :
    a ≤ sin a * (cos a + (7 : ℝ) / 2 * sin a) := by
  by_cases ha1 : a ≤ 1
  · let sa : ℝ := a - a ^ 3 / 6
    let ca : ℝ := 1 - a ^ 2 / 2
    have hsa_le : sa ≤ sin a := sin_ge_sub_cube ha0.le
    have hca_le : ca ≤ cos a := cos_ge_one_sub_half_sq a
    have ha2_le : a ^ 2 ≤ 1 := by
      have := mul_self_le_mul_self ha0.le ha1
      simpa [sq] using this
    have ha3_le : a ^ 3 ≤ a := by
      calc a ^ 3 = a * a ^ 2 := by ring
        _ ≤ a * 1 := mul_le_mul_of_nonneg_left ha2_le ha0.le
        _ = a := mul_one a
    have hsa_pos : 0 < sa := by dsimp only [sa]; linarith
    have hca_pos : 0 < ca := by dsimp only [ca]; linarith
    have hlin_le : ca + (7 : ℝ) / 2 * sa ≤ cos a + (7 : ℝ) / 2 * sin a := by linarith
    have hprod_le : sa * (ca + (7 : ℝ) / 2 * sa) ≤ sin a * (cos a + (7 : ℝ) / 2 * sin a) :=
      mul_le_mul hsa_le hlin_le (by positivity) (lt_of_lt_of_le hsa_pos hsa_le).le
    have hpoly_pos : 0 ≤ sa * (ca + (7 : ℝ) / 2 * sa) - a := by
      have hid : sa * (ca + (7 : ℝ) / 2 * sa) - a =
          a ^ 2 * ((7 : ℝ) / 2 - (2 : ℝ) / 3 * a - (7 : ℝ) / 6 * a ^ 2 +
                   (1 : ℝ) / 12 * a ^ 3 + (7 : ℝ) / 72 * a ^ 4) := by
        dsimp only [sa, ca]; ring
      rw [hid]
      have ha3_nn : 0 ≤ a ^ 3 := pow_nonneg ha0.le 3
      have ha4_nn : 0 ≤ a ^ 4 := pow_nonneg ha0.le 4
      refine mul_nonneg (sq_nonneg a) ?_
      linarith
    linarith
  · push Not at ha1
    have hsin1 : (5 : ℝ) / 6 ≤ sin 1 := by
      have h := sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 1)
      linarith
    have hsa : (5 : ℝ) / 6 ≤ sin a :=
      le_trans hsin1 (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hapi2 ha1.le)
    have hca : 0 ≤ cos a := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hapi2⟩
    have hsq : ((5 : ℝ) / 6) ^ 2 ≤ sin a ^ 2 := by
      have := mul_self_le_mul_self (by norm_num) hsa
      simpa [sq] using this
    have hprod : (7 : ℝ) / 2 * ((5 : ℝ) / 6) ^ 2 ≤ sin a * (cos a + (7 : ℝ) / 2 * sin a) := by
      have hnn : 0 ≤ sin a * cos a := mul_nonneg (by linarith) hca
      calc (7 : ℝ) / 2 * ((5 : ℝ) / 6) ^ 2
          ≤ (7 : ℝ) / 2 * sin a ^ 2 := by linarith
        _ ≤ sin a * cos a + (7 : ℝ) / 2 * sin a ^ 2 := by linarith
        _ = sin a * (cos a + (7 : ℝ) / 2 * sin a) := by ring
    have ha_lt : a < (8 : ℝ) / 5 := lt_of_le_of_lt hapi2 pi_div_two_lt
    linarith

private lemma corner_four_w_bounds (A : CircularArc) (hA : Fits thinTriangle A)
    (ha_le_pi2 : A.a ≤ π / 2) (sign : ℝ) (hsign : sign ^ 2 = 1)
    (hend : endpoints A sign = (4, 0)) :
    let u₁ : Point := (cos A.a * A.middle.1 - (sign * sin A.a) * A.middle.2,
                       (sign * sin A.a) * A.middle.1 + cos A.a * A.middle.2)
    let T₁ : Point := (sign * u₁.2, -sign * u₁.1)
    u₁.1 ^ 2 + u₁.2 ^ 2 = 1 ∧
    T₁.1 ^ 2 + T₁.2 ^ 2 = 1 ∧
    0 ≤ T₁.2 ∧
    T₁.1 + 4 * T₁.2 ≤ 0 ∧
    0 ≤ -sin A.a * u₁.2 + cos A.a * T₁.2 ∧
    2 * A.r * sin A.a *
      (-(-sin A.a * u₁.1 + cos A.a * T₁.1) + 4 * (-sin A.a * u₁.2 + cos A.a * T₁.2)) ≤ 8 := by
  let u₁ : Point := (cos A.a * A.middle.1 - (sign * sin A.a) * A.middle.2,
                     (sign * sin A.a) * A.middle.1 + cos A.a * A.middle.2)
  let T₁ : Point := (sign * u₁.2, -sign * u₁.1)
  have hu₁ : u₁.1 ^ 2 + u₁.2 ^ 2 = 1 := by
    calc u₁.1 ^ 2 + u₁.2 ^ 2
        = (cos A.a ^ 2 + sign ^ 2 * sin A.a ^ 2) * (A.middle.1 ^ 2 + A.middle.2 ^ 2) := by
            dsimp only [u₁]; ring
      _ = 1 := by rw [hsign, one_mul, cos_sq_add_sin_sq, A.unit, mul_one]
  have hT₁ : T₁.1 ^ 2 + T₁.2 ^ 2 = 1 := by
    calc T₁.1 ^ 2 + T₁.2 ^ 2 = sign ^ 2 * (u₁.1 ^ 2 + u₁.2 ^ 2) := by dsimp only [T₁]; ring
      _ = 1 := by rw [hsign, one_mul, hu₁]
  have hc1 : A.center.1 + A.r * u₁.1 = 4 := congrArg Prod.fst hend
  have hc2 : A.center.2 + A.r * u₁.2 = 0 := congrArg Prod.snd hend
  have hw_step (ψ : ℝ) (hψ0 : 0 < ψ) (hψa : ψ ≤ A.a) :
      0 ≤ -sin ψ * u₁.2 + cos ψ * T₁.2 ∧
      (-sin ψ * u₁.1 + cos ψ * T₁.1) + 4 * (-sin ψ * u₁.2 + cos ψ * T₁.2) ≤ 0 ∧
      2 * A.r * sin ψ *
        (-(-sin ψ * u₁.1 + cos ψ * T₁.1) + 4 * (-sin ψ * u₁.2 + cos ψ * T₁.2)) ≤ 8 := by
    let u_ψ : Point := (cos (2 * ψ) * u₁.1 + sin (2 * ψ) * T₁.1,
                        cos (2 * ψ) * u₁.2 + sin (2 * ψ) * T₁.2)
    have hu_ψ : u_ψ.1 ^ 2 + u_ψ.2 ^ 2 = 1 := by
      have horth : u₁.1 * T₁.1 + u₁.2 * T₁.2 = 0 := by dsimp only [T₁]; ring
      calc u_ψ.1 ^ 2 + u_ψ.2 ^ 2
          = cos (2 * ψ) ^ 2 * (u₁.1 ^ 2 + u₁.2 ^ 2) +
            sin (2 * ψ) ^ 2 * (T₁.1 ^ 2 + T₁.2 ^ 2) +
            2 * cos (2 * ψ) * sin (2 * ψ) * (u₁.1 * T₁.1 + u₁.2 * T₁.2) := by
              dsimp only [u_ψ]; ring
        _ = cos (2 * ψ) ^ 2 + sin (2 * ψ) ^ 2 := by rw [hu₁, hT₁, horth]; ring
        _ = 1 := cos_sq_add_sin_sq (2 * ψ)
    have hdot_ψ : A.middle.1 * u_ψ.1 + A.middle.2 * u_ψ.2 = cos (A.a - 2 * ψ) := by
      have hd1 : A.middle.1 * u₁.1 + A.middle.2 * u₁.2 = cos A.a := by
        dsimp only [u₁]; linear_combination cos A.a * A.unit
      have hd2 : A.middle.1 * T₁.1 + A.middle.2 * T₁.2 = sin A.a := by
        calc A.middle.1 * T₁.1 + A.middle.2 * T₁.2
            = sign ^ 2 * sin A.a * (A.middle.1 ^ 2 + A.middle.2 ^ 2) := by
                dsimp only [T₁, u₁]; ring
          _ = sin A.a := by rw [hsign, A.unit]; ring
      calc A.middle.1 * u_ψ.1 + A.middle.2 * u_ψ.2
          = cos (2 * ψ) * (A.middle.1 * u₁.1 + A.middle.2 * u₁.2) +
            sin (2 * ψ) * (A.middle.1 * T₁.1 + A.middle.2 * T₁.2) := by
              dsimp only [u_ψ]; ring
        _ = cos A.a * cos (2 * ψ) + sin A.a * sin (2 * ψ) := by rw [hd1, hd2]; ring
        _ = cos (A.a - 2 * ψ) := (cos_sub A.a (2 * ψ)).symm
    have habs : |A.a - 2 * ψ| ≤ A.a := abs_le.mpr ⟨by linarith, by linarith⟩
    have hcos_le : cos A.a ≤ cos (A.a - 2 * ψ) := by
      rw [← cos_abs (A.a - 2 * ψ)]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) A.angle.2 habs
    have hmem := hA u_ψ hu_ψ (hdot_ψ.symm ▸ hcos_le)
    let w1 : ℝ := -sin ψ * u₁.1 + cos ψ * T₁.1
    let w2 : ℝ := -sin ψ * u₁.2 + cos ψ * T₁.2
    have hpt1 : A.center.1 + A.r * u_ψ.1 = 4 + 2 * A.r * sin ψ * w1 := by
      dsimp only [u_ψ, w1]
      rw [cos_two_mul_sin, sin_two_mul]
      linarith [hc1]
    have hpt2 : A.center.2 + A.r * u_ψ.2 = 2 * A.r * sin ψ * w2 := by
      dsimp only [u_ψ, w2]
      rw [cos_two_mul_sin, sin_two_mul]
      linarith [hc2]
    obtain ⟨hm0, hm1, hm2⟩ := hmem
    dsimp only at hm0 hm1 hm2
    rw [hpt2] at hm0
    rw [hpt1, hpt2] at hm1 hm2
    have hsin_pos : 0 < sin ψ :=
      sin_pos_of_pos_of_lt_pi hψ0 (by linarith [pi_pos])
    have hk_pos : 0 < 2 * A.r * sin ψ := mul_pos (by linarith [A.pos]) hsin_pos
    refine ⟨nonneg_of_mul_nonneg_right hm0 hk_pos, ?_, ?_⟩
    · have h1 : (2 * A.r * sin ψ) * (w1 + 4 * w2) ≤ 0 := by linarith
      exact nonpos_of_mul_nonpos_right h1 hk_pos
    · linarith
  have hT_y : 0 ≤ T₁.2 := by
    by_contra hlt
    push Not at hlt
    let ψ : ℝ := min A.a (min 1 (-T₁.2 / 4))
    have hψ_pos : 0 < ψ := lt_min A.angle.1 (lt_min (by norm_num) (by linarith))
    have hψ_le_a : ψ ≤ A.a := min_le_left _ _
    have hψ_le1 : ψ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hψ_le_t : ψ ≤ -T₁.2 / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
    have h0 := (hw_step ψ hψ_pos hψ_le_a).1
    have hu2_abs : |u₁.2| ≤ 1 := abs_snd_le_of_sq_add_sq_le (by norm_num) (by rw [hu₁]; norm_num)
    have hu2_ge : -1 ≤ u₁.2 := (abs_le.mp hu2_abs).1
    have hsin_nn : 0 ≤ sin ψ :=
      sin_nonneg_of_nonneg_of_le_pi hψ_pos.le (by linarith [pi_gt_three])
    have hsin_hi : sin ψ ≤ ψ := sin_le hψ_pos.le
    have hterm1 : -sin ψ * u₁.2 ≤ ψ := by
      have hm := mul_le_mul_of_nonneg_left hu2_ge hsin_nn
      linarith
    have hcos_ge : (1 : ℝ) / 2 ≤ cos ψ := by
      have hc := cos_ge_one_sub_half_sq ψ
      have hsq : ψ ^ 2 ≤ 1 := by
        have := mul_self_le_mul_self hψ_pos.le hψ_le1
        simpa [sq] using this
      linarith
    have hterm2 : cos ψ * T₁.2 ≤ (1 : ℝ) / 2 * T₁.2 :=
      mul_le_mul_of_nonpos_right hcos_ge hlt.le
    linarith
  have hT_sl : T₁.1 + 4 * T₁.2 ≤ 0 := by
    by_contra hgt
    push Not at hgt
    let δ : ℝ := T₁.1 + 4 * T₁.2
    have hδ_pos : 0 < δ := hgt
    let ψ : ℝ := min A.a (min 1 (δ / 20))
    have hψ_pos : 0 < ψ := lt_min A.angle.1 (lt_min (by norm_num) (by positivity))
    have hψ_le_a : ψ ≤ A.a := min_le_left _ _
    have hψ_le1 : ψ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hψ_le_d : ψ ≤ δ / 20 := le_trans (min_le_right _ _) (min_le_right _ _)
    have h1 := (hw_step ψ hψ_pos hψ_le_a).2.1
    have hu1_abs : |u₁.1| ≤ 1 := abs_le_of_sq_add_sq_le (by norm_num) (by rw [hu₁]; norm_num)
    have hu2_abs : |u₁.2| ≤ 1 := abs_snd_le_of_sq_add_sq_le (by norm_num) (by rw [hu₁]; norm_num)
    have hu_lin : u₁.1 + 4 * u₁.2 ≤ 5 := by
      rw [abs_le] at hu1_abs hu2_abs
      linarith
    have hsin_nn : 0 ≤ sin ψ :=
      sin_nonneg_of_nonneg_of_le_pi hψ_pos.le (by linarith [pi_gt_three])
    have hsin_hi : sin ψ ≤ ψ := sin_le hψ_pos.le
    have hterm1 : -(5 * ψ) ≤ -sin ψ * (u₁.1 + 4 * u₁.2) := by
      have hm := mul_le_mul_of_nonneg_left hu_lin hsin_nn
      linarith
    have hcos_ge : (1 : ℝ) / 2 ≤ cos ψ := by
      have hc := cos_ge_one_sub_half_sq ψ
      have hsq : ψ ^ 2 ≤ 1 := by
        have := mul_self_le_mul_self hψ_pos.le hψ_le1
        simpa [sq] using this
      linarith
    have hterm2 : (1 : ℝ) / 2 * δ ≤ cos ψ * δ :=
      mul_le_mul_of_nonneg_right hcos_ge hδ_pos.le
    have hexp : (-sin ψ * u₁.1 + cos ψ * T₁.1) + 4 * (-sin ψ * u₁.2 + cos ψ * T₁.2) =
        -sin ψ * (u₁.1 + 4 * u₁.2) + cos ψ * δ := by
      dsimp only [δ]; ring
    rw [hexp] at h1
    linarith
  have h_end := hw_step A.a A.angle.1 (le_refl A.a)
  exact ⟨hu₁, hT₁, hT_y, hT_sl, h_end.1, h_end.2.2⟩

private lemma not_four_zero_pos (A : CircularArc) (hA : Longest thinTriangle A) :
    endpoints A 1 ≠ (4, 0) := by
  intro hend
  have ha_le_pi2 : A.a ≤ π / 2 := longest_thin_le_pi2 A hA
  have hwb := corner_four_w_bounds A hA.1 ha_le_pi2 1 (by norm_num) hend
  dsimp only at hwb
  obtain ⟨hu₁, hT₁, hTy, hTsl, _, hbd⟩ := hwb
  let tx : ℝ := 1 * (1 * sin A.a * A.middle.1 + cos A.a * A.middle.2)
  let ty : ℝ := -(1 : ℝ) * (cos A.a * A.middle.1 - 1 * sin A.a * A.middle.2)
  change tx ^ 2 + ty ^ 2 = 1 at hT₁
  change 0 ≤ ty at hTy
  change tx + 4 * ty ≤ 0 at hTsl
  have htx_np : tx ≤ 0 := by linarith
  have h17_ty : 17 * ty ^ 2 ≤ 1 := by
    have h4 : (4 * ty) ^ 2 ≤ (-tx) ^ 2 := by
      have := mul_self_le_mul_self (by positivity) (show 4 * ty ≤ -tx by linarith)
      simpa [sq] using this
    linarith
  have hty_le : ty ≤ (1 : ℝ) / 4 :=
    le_of_sq_le_sq_nonneg (by norm_num) (by linarith)
  have htx_ge : (19 : ℝ) / 20 ≤ -tx := by
    have hsq : ((19 : ℝ) / 20) ^ 2 ≤ (-tx) ^ 2 := by
      have : (-tx) ^ 2 = 1 - ty ^ 2 := by linarith
      linarith
    exact le_of_sq_le_sq_nonneg (by linarith) hsq
  have hc_coeff : 1 ≤ -tx + 4 * ty := by
    have hsq : (1 : ℝ) ^ 2 ≤ (-tx + 4 * ty) ^ 2 := by
      have hid : (-tx + 4 * ty) ^ 2 = (tx ^ 2 + ty ^ 2) + 15 * ty ^ 2 + 8 * ((-tx) * ty) := by
        ring
      rw [hid, hT₁]
      have hprod : 0 ≤ (-tx) * ty := mul_nonneg (by linarith) hTy
      linarith [sq_nonneg ty]
    exact le_of_sq_le_sq_nonneg (by linarith) hsq
  have hs_coeff : (7 : ℝ) / 2 ≤ -4 * tx - ty := by linarith
  have hcos_nn : 0 ≤ cos A.a :=
    cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, A.angle.1], ha_le_pi2⟩
  have hsin_pos : 0 < sin A.a :=
    sin_pos_of_pos_of_lt_pi A.angle.1 (by linarith [pi_pos])
  have hw_eq :
      -(-sin A.a * (cos A.a * A.middle.1 - 1 * sin A.a * A.middle.2) + cos A.a * tx) +
      4 * (-sin A.a * (1 * sin A.a * A.middle.1 + cos A.a * A.middle.2) + cos A.a * ty) =
      (-tx + 4 * ty) * cos A.a + (-4 * tx - ty) * sin A.a := by
    dsimp only [tx, ty]; ring
  rw [hw_eq] at hbd
  have hlin_ge : cos A.a + (7 : ℝ) / 2 * sin A.a ≤
      (-tx + 4 * ty) * cos A.a + (-4 * tx - ty) * sin A.a := by
    have h1 := mul_le_mul_of_nonneg_right hc_coeff hcos_nn
    have h2 := mul_le_mul_of_nonneg_right hs_coeff hsin_pos.le
    linarith
  have hpoly := sin_poly_bound A.angle.1 ha_le_pi2
  have hlen_le : length A ≤ 8 := by
    change 2 * A.r * A.a ≤ 8
    have hm1 : 2 * A.r * A.a ≤ 2 * A.r * (sin A.a * (cos A.a + (7 : ℝ) / 2 * sin A.a)) :=
      mul_le_mul_of_nonneg_left hpoly (by linarith [A.pos])
    have hm2 : 2 * A.r * sin A.a * (cos A.a + (7 : ℝ) / 2 * sin A.a) ≤
        2 * A.r * sin A.a * ((-tx + 4 * ty) * cos A.a + (-4 * tx - ty) * sin A.a) :=
      mul_le_mul_of_nonneg_left hlin_ge (mul_nonneg (by linarith [A.pos]) hsin_pos.le)
    linarith
  obtain ⟨B_ref, hB_fits, hB_len⟩ := exists_ref_arc
  have hmax := hA.2 B_ref hB_fits
  linarith

private lemma not_four_zero_neg (A : CircularArc) (hA : Longest thinTriangle A) :
    endpoints A (-1) ≠ (4, 0) := by
  intro hend
  have ha_le_pi2 : A.a ≤ π / 2 := longest_thin_le_pi2 A hA
  have hwb := corner_four_w_bounds A hA.1 ha_le_pi2 (-1) (by norm_num) hend
  dsimp only at hwb
  obtain ⟨hu₁, hT₁, hTy, hTsl, hwy, hbd⟩ := hwb
  let u1x : ℝ := cos A.a * A.middle.1 - (-1 * sin A.a) * A.middle.2
  let u1y : ℝ := (-1 * sin A.a) * A.middle.1 + cos A.a * A.middle.2
  let tx : ℝ := (-1 : ℝ) * u1y
  let ty : ℝ := -(-1 : ℝ) * u1x
  change u1x ^ 2 + u1y ^ 2 = 1 at hu₁
  change tx ^ 2 + ty ^ 2 = 1 at hT₁
  change 0 ≤ ty at hTy
  change tx + 4 * ty ≤ 0 at hTsl
  change 0 ≤ -sin A.a * u1y + cos A.a * ty at hwy
  let wx : ℝ := -sin A.a * u1x + cos A.a * tx
  let wy : ℝ := -sin A.a * u1y + cos A.a * ty
  change 2 * A.r * sin A.a * (-wx + 4 * wy) ≤ 8 at hbd
  have hcos_nn : 0 ≤ cos A.a :=
    cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, A.angle.1], ha_le_pi2⟩
  have hsin_pos : 0 < sin A.a :=
    sin_pos_of_pos_of_lt_pi A.angle.1 (by linarith [pi_pos])
  have hu1x_eq : u1x = ty := by dsimp only [ty]; ring
  have hu1y_eq : u1y = -tx := by dsimp only [tx]; ring
  have hwx_eq : wx = -sin A.a * ty + cos A.a * tx := by dsimp only [wx]; rw [hu1x_eq]
  have hwy_eq : wy = sin A.a * tx + cos A.a * ty := by dsimp only [wy]; rw [hu1y_eq]; ring
  have htx_np : tx ≤ 0 := by linarith
  have hw_unit : wx ^ 2 + wy ^ 2 = 1 := by
    rw [hwx_eq, hwy_eq]
    calc (-sin A.a * ty + cos A.a * tx) ^ 2 + (sin A.a * tx + cos A.a * ty) ^ 2
        = (sin A.a ^ 2 + cos A.a ^ 2) * (tx ^ 2 + ty ^ 2) := by ring
      _ = 1 := by rw [sin_sq_add_cos_sq, hT₁, mul_one]
  have hwx_np : wx ≤ 0 := by
    rw [hwx_eq]
    have h1 : 0 ≤ sin A.a * ty := mul_nonneg hsin_pos.le hTy
    have h2 : cos A.a * tx ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcos_nn htx_np
    linarith
  have hw_ge1 : 1 ≤ -wx + 4 * wy := by
    have hsq : (1 : ℝ) ^ 2 ≤ (-wx + 4 * wy) ^ 2 := by
      have hid : (-wx + 4 * wy) ^ 2 = (wx ^ 2 + wy ^ 2) + 15 * wy ^ 2 + 8 * ((-wx) * wy) := by
        ring
      rw [hid, hw_unit]
      have hprod : 0 ≤ (-wx) * wy := mul_nonneg (by linarith) hwy
      linarith [sq_nonneg wy]
    exact le_of_sq_le_sq_nonneg (by linarith) hsq
  have hchord_le8 : 2 * A.r * sin A.a ≤ 8 := by
    have hm := mul_le_mul_of_nonneg_left hw_ge1 (mul_nonneg (by linarith [A.pos]) hsin_pos.le)
    linarith
  have hty_pos : 0 < ty := by
    refine lt_of_le_of_ne hTy ?_
    intro h0
    have h0' : ty = 0 := h0.symm
    have htx_sq : tx ^ 2 = 1 := by rw [h0'] at hT₁; linarith
    have htx_m1 : tx = -1 := by
      rcases sq_eq_one_iff.mp htx_sq with h1 | hm1
      · exfalso; linarith
      · exact hm1
    have hwy_val : wy = -sin A.a := by rw [hwy_eq, h0', htx_m1]; ring
    linarith
  have h4sin_le_cos : 4 * sin A.a ≤ cos A.a := by
    have h1 : 4 * sin A.a * ty ≤ sin A.a * (-tx) := by
      have hm := mul_le_mul_of_nonneg_left (show 4 * ty ≤ -tx by linarith) hsin_pos.le
      linarith
    have h2 : sin A.a * (-tx) ≤ cos A.a * ty := by linarith [hwy, hwy_eq]
    exact le_of_mul_le_mul_right (le_trans h1 h2) hty_pos
  have h17_sin : 17 * sin A.a ^ 2 ≤ 1 := by
    have hsq : (4 * sin A.a) ^ 2 ≤ cos A.a ^ 2 := by
      have := mul_self_le_mul_self (by positivity) h4sin_le_cos
      simpa [sq] using this
    linarith [sin_sq_add_cos_sq A.a]
  have hsin_hi : sin A.a ≤ (65 : ℝ) / 268 := by
    have hsq : sin A.a ^ 2 ≤ ((65 : ℝ) / 268) ^ 2 := by
      linarith [show (1 : ℝ) ≤ 17 * ((65 : ℝ) / 268) ^ 2 by norm_num]
    exact le_of_sq_le_sq_nonneg (by norm_num) hsq
  have ha_le_half : A.a ≤ (1 : ℝ) / 2 := by
    by_contra hgt
    push Not at hgt
    have hs_half : (23 : ℝ) / 48 ≤ sin ((1 : ℝ) / 2) := by
      have h := sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
      linarith
    have hsa : (23 : ℝ) / 48 ≤ sin A.a :=
      le_trans hs_half
        (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) ha_le_pi2 hgt.le)
    linarith
  have ha_step1 : A.a ≤ (390 : ℝ) / 1541 := by
    have hcube := sin_ge_sub_cube A.angle.1.le
    have hsq : A.a ^ 2 ≤ ((1 : ℝ) / 2) ^ 2 := by
      have := mul_self_le_mul_self A.angle.1.le ha_le_half
      simpa [sq] using this
    have h3 : A.a ^ 3 ≤ A.a * ((1 : ℝ) / 4) := by
      calc A.a ^ 3 = A.a * A.a ^ 2 := by ring
        _ ≤ A.a * ((1 : ℝ) / 2) ^ 2 := mul_le_mul_of_nonneg_left hsq A.angle.1.le
        _ = A.a * ((1 : ℝ) / 4) := by norm_num
    linarith
  have ha_step2 : A.a ≤ (2452 : ℝ) / 10000 := by
    have hcube := sin_ge_sub_cube A.angle.1.le
    have hsq : A.a ^ 2 ≤ ((390 : ℝ) / 1541) ^ 2 := by
      have := mul_self_le_mul_self A.angle.1.le ha_step1
      simpa [sq] using this
    have h3 : A.a ^ 3 ≤ A.a * ((390 : ℝ) / 1541) ^ 2 := by
      calc A.a ^ 3 = A.a * A.a ^ 2 := by ring
        _ ≤ A.a * ((390 : ℝ) / 1541) ^ 2 := mul_le_mul_of_nonneg_left hsq A.angle.1.le
    linarith
  have ha_ratio : 8 * A.a ≤ ((8081 : ℝ) / 1000) * sin A.a := by
    have hcube := sin_ge_sub_cube A.angle.1.le
    have hsq : A.a ^ 2 ≤ ((2452 : ℝ) / 10000) ^ 2 := by
      have := mul_self_le_mul_self A.angle.1.le ha_step2
      simpa [sq] using this
    have h3 : A.a ^ 3 ≤ A.a * ((2452 : ℝ) / 10000) ^ 2 := by
      calc A.a ^ 3 = A.a * A.a ^ 2 := by ring
        _ ≤ A.a * ((2452 : ℝ) / 10000) ^ 2 := mul_le_mul_of_nonneg_left hsq A.angle.1.le
    linarith
  have hlen_le : length A ≤ (8081 : ℝ) / 1000 := by
    change 2 * A.r * A.a ≤ (8081 : ℝ) / 1000
    have hm1 := mul_le_mul_of_nonneg_left ha_ratio (by linarith [A.pos] : 0 ≤ 2 * A.r)
    linarith
  obtain ⟨B_ref, hB_fits, hB_len⟩ := exists_ref_arc
  have hmax := hA.2 B_ref hB_fits
  linarith

private noncomputable def reflectArc (A : CircularArc) : CircularArc :=
  ⟨(-A.center.1, A.center.2), (-A.middle.1, A.middle.2),
   by linear_combination A.unit, A.r, A.pos, A.a, A.angle⟩

private lemma reflectArc_fits (A : CircularArc) (hA : Fits thinTriangle A) :
    Fits thinTriangle (reflectArc A) := by
  intro u hu hb
  change cos A.a ≤ (-A.middle.1) * u.1 + A.middle.2 * u.2 at hb
  let u' : Point := (-u.1, u.2)
  have hu' : u'.1 ^ 2 + u'.2 ^ 2 = 1 := by dsimp only [u']; linear_combination hu
  have hb' : cos A.a ≤ A.middle.1 * u'.1 + A.middle.2 * u'.2 := by dsimp only [u']; linarith
  obtain ⟨h0, h1, h2⟩ := hA u' hu' hb'
  dsimp only [u'] at h0 h1 h2
  change 0 ≤ A.center.2 + A.r * u.2 ∧
    (-A.center.1 + A.r * u.1) + 4 * (A.center.2 + A.r * u.2) ≤ 4 ∧
    -(-A.center.1 + A.r * u.1) + 4 * (A.center.2 + A.r * u.2) ≤ 4
  exact ⟨h0, by linarith, by linarith⟩

private lemma reflectArc_longest (A : CircularArc) (hA : Longest thinTriangle A) :
    Longest thinTriangle (reflectArc A) := by
  refine ⟨reflectArc_fits A hA.1, ?_⟩
  intro B hB
  change length B ≤ 2 * A.r * A.a
  exact hA.2 B hB

private lemma endpoints_reflectArc (A : CircularArc) (sign : ℝ) :
    endpoints (reflectArc A) (-sign) = (-(endpoints A sign).1, (endpoints A sign).2) := by
  apply Prod.ext <;> dsimp only [endpoints, reflectArc] <;> ring

theorem h2_proof :
    ∀ A, Longest thinTriangle A → ¬corner (endpoints A 1) ∧ ¬corner (endpoints A (-1)) := by
  intro A hA
  constructor
  · rintro (h_m4 | h_p4 | h_top)
    · have href : endpoints (reflectArc A) (-1) = (4, 0) := by
        have h := endpoints_reflectArc A 1
        rw [h_m4] at h
        simpa using h
      exact not_four_zero_neg (reflectArc A) (reflectArc_longest A hA) href
    · exact not_four_zero_pos A hA h_p4
    · exact not_top_corner A hA 1 (by norm_num) h_top
  · rintro (h_m4 | h_p4 | h_top)
    · have href : endpoints (reflectArc A) 1 = (4, 0) := by
        have h := endpoints_reflectArc A (-1)
        rw [neg_neg, h_m4] at h
        simpa using h
      exact not_four_zero_pos (reflectArc A) (reflectArc_longest A hA) href
    · exact not_four_zero_neg A hA h_p4
    · exact not_top_corner A hA (-1) (by norm_num) h_top

end OMA.P_mo_460021_R1_H2

theorem OMA.solution : OMA.R_mo_460021_R1.H2 :=
  OMA.P_mo_460021_R1_H2.h2_proof
