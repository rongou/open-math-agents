import OMAStatements.S_mo_401286

open OMA.S_mo_401286

namespace OMA.P_mo_401286
open Complex Real Set MeasureTheory

lemma ph_add (p q : ℝ) : phase (p + q) = phase p * phase q := by
  unfold phase
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

lemma ph_zero : phase 0 = 1 := by simp [phase]

lemma ph_ne (t : ℝ) : phase t ≠ 0 := Complex.exp_ne_zero _

lemma ph_norm (t : ℝ) : ‖phase t‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

lemma ph_sub (p q : ℝ) : phase (p - q) = phase p / phase q := by
  apply (eq_div_iff (ph_ne q)).2
  rw [← ph_add, sub_add_cancel]

lemma ph_pow (p : ℝ) (n : ℕ) : phase p ^ n = phase ((n : ℝ) * p) := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma ph_int (n : ℤ) : phase n = 1 := by
  unfold phase
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I n using 1 <;> ring

noncomputable def E (k : ℤ) (t : ℝ) : ℂ := phase ((k : ℝ) * t)
noncomputable def L (k : ℤ) : ℂ := (2 * Real.pi : ℝ) * (k : ℂ) * Complex.I

lemma E_deriv (k : ℤ) (t : ℝ) : HasDerivAt (E k) (E k t * L k) t := by
  have h := ((hasDerivAt_id t).const_mul (2 * Real.pi * (k : ℝ))).ofReal_comp.mul_const Complex.I
  convert h.cexp using 1 <;> simp [E, phase, L, mul_assoc]
  funext y
  simp [E, phase, mul_assoc]

lemma E_cont (k : ℤ) : Continuous (E k) := continuous_iff_continuousAt.mpr fun t => (E_deriv k t).continuousAt

lemma E_add (k l : ℤ) (t : ℝ) : E (k + l) t = E k t * E l t := by
  unfold E
  rw [Int.cast_add, add_mul, ph_add]

lemma E_ne (k : ℤ) (t : ℝ) : E k t ≠ 0 := ph_ne _

lemma E_norm (k : ℤ) (t : ℝ) : ‖E k t‖ = 1 := ph_norm _

lemma E_ends (k : ℤ) : E k 1 = E k 0 := by simp [E, ph_zero, ph_int]

lemma wind_factor (A C : ℂ) (k d : ℤ) (hA : A ≠ 0) (hC : ‖C‖ < 1) :
    winding (fun t => A * E k t * (1 + C * E d t)) = (k : ℝ) := by
  let U : ℝ → ℂ := fun t => 1 + C * E d t
  let D : ℝ → ℂ := fun t => C * (E d t * L d)
  have hU (t : ℝ) : U t ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_of_norm_lt_one
    simpa [norm_mul, E_norm] using hC
  have hUn (t : ℝ) : U t ≠ 0 := Complex.slitPlane_ne_zero (hU t)
  have hu (t : ℝ) : HasDerivAt U (D t) t := by
    exact ((E_deriv d t).const_mul C).const_add 1
  have hlog (t : ℝ) : HasDerivAt (fun s => Complex.log (U s)) ((U t)⁻¹ * D t) t :=
    (Complex.hasDerivAt_log (hU t)).comp t (hu t)
  have hF (t : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ) * L k + Complex.log (U s))
      (L k + (U t)⁻¹ * D t) t := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * L k) (L k) t := by
      simpa only [id_eq, Complex.ofReal_one, one_mul] using (hasDerivAt_id t).ofReal_comp.mul_const (L k)
    exact h1.add (hlog t)
  have hg (t : ℝ) : deriv (fun s => A * E k s * U s) t / (A * E k t * U t) =
      L k + (U t)⁻¹ * D t := by
    have hd : HasDerivAt (fun s => A * E k s * U s) _ t := ((E_deriv k t).const_mul A).mul (hu t)
    rw [hd.deriv]
    field_simp [hA, E_ne, hUn]
    <;> ring
  have hc : Continuous (fun t => L k + (U t)⁻¹ * D t) := by
    have huc : Continuous U := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
    exact continuous_const.add ((huc.inv₀ hUn).mul (continuous_const.mul ((E_cont d).mul continuous_const)))
  have hi : IntervalIntegrable (fun t : ℝ => L k + (U t)⁻¹ * D t) MeasureTheory.volume 0 1 :=
    hc.intervalIntegrable 0 1
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ => hF t) hi
  unfold winding
  change (∫ t in (0:ℝ)..1, (deriv (fun s => A * E k s * U s) t / (A * E k t * U t)).im) / _ = _
  simp_rw [hg]
  have him := intervalIntegral.intervalIntegral_im hi
  simp only [RCLike.im_eq_complex_im] at him
  rw [him, hI]
  simp [U, E_ends, L, Complex.mul_im, Complex.mul_re, div_eq_iff (ne_of_gt Real.two_pi_pos)]
  <;> ring

lemma wind_sum (A B : ℂ) (k l : ℤ) (h : ‖B‖ < ‖A‖) :
    winding (fun t => A * E k t + B * E l t) = (k : ℝ) := by
  have hA : A ≠ 0 := by
    intro he
    simp [he] at h
    exact (not_lt_of_ge (norm_nonneg B)) h
  have hC : ‖B / A‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hA)]
    exact h
  have he : (fun t => A * E k t + B * E l t) =
      (fun t => A * E k t * (1 + B / A * E (l-k) t)) := by
    funext t
    have hE : E l t = E k t * E (l-k) t := by rw [← E_add]; congr 1; ring
    rw [hE]
    field_simp
    <;> ring
  rw [he]
  exact wind_factor A (B / A) k (l-k) hA hC

lemma wind_single (A : ℂ) (k : ℤ) (hA : A ≠ 0) :
    winding (fun t => A * E k t) = (k : ℝ) := by
  simpa using wind_factor A 0 k 0 hA (by simp)

lemma ratio_pow (r s p q : ℝ) (n : ℤ) (m : ℕ) (t : ℝ) :
    (((r : ℂ) * phase (p + (n : ℝ)*t)) / ((s : ℂ) * phase q)) ^ m =
      ((r / s : ℝ) : ℂ)^m * phase ((m:ℝ)*(p-q)) * E ((m:ℤ)*n) t := by
  rw [mul_div_mul_comm, ← Complex.ofReal_div, ← ph_sub, mul_pow, ph_pow]
  unfold E
  rw [mul_assoc, ← ph_add]
  congr 2
  push_cast
  ring

lemma amp_norm (r s p : ℝ) (m : ℕ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ‖((r / s : ℝ) : ℂ)^m * phase p‖ = (r/s)^m := by
  rw [norm_mul, ph_norm, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr hs)]

lemma phase_kernel (p q : ℝ) (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0)
    (hc : Nat.Coprime m n) (he : phase p ^ m = phase q ^ n) :
    ∃ t : ℝ, phase p = phase ((n:ℝ)*t) ∧ phase q = phase ((m:ℝ)*t) := by
  obtain ⟨c, hc1, hc2⟩ := (pow_eq_pow_iff_of_coprime hc).mp he
  have hnc : ‖c‖ ^ n = 1 := by simpa [norm_pow, ph_norm] using congrArg norm hc1.symm
  have hcn : ‖c‖ = 1 := by
    rcases lt_trichotomy ‖c‖ 1 with h|h|h
    · exact False.elim ((pow_lt_one₀ (norm_nonneg _) h hn).ne hnc)
    · exact h
    · exact False.elim ((one_lt_pow₀ h hn).ne' hnc)
  have hcm : c ∈ Set.range (fun x : ℝ => Complex.exp ((x:ℂ)*Complex.I)) := by
    rw [Complex.range_exp_mul_I, Metric.mem_sphere, dist_zero_right, hcn]
  obtain ⟨θ,hθ⟩ := hcm
  have ht : phase (θ/(2*Real.pi)) = c := by
    unfold phase
    rw [show 2 * Real.pi * (θ / (2*Real.pi)) = θ by field_simp [Real.pi_ne_zero]]
    exact hθ
  refine ⟨θ/(2*Real.pi), ?_, ?_⟩
  · rw [← ph_pow, ht, hc1]
  · rw [← ph_pow, ht, hc2]

end OMA.P_mo_401286

open OMA.P_mo_401286 Set

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_401286.main := by
  intro a b f ha hb hcont hconv h0 ha0 hrange hpos hsmooth x y hx hy v w hv hw α β hdis
  rcases hv with ⟨hv1,hv2,hvc,hvd⟩
  rcases hw with ⟨hw1,hw2,hwc,hwd⟩
  have hx' : x ∈ Icc 0 a := ⟨hx.1.le,hx.2.le⟩
  have hy' : y ∈ Icc 0 a := ⟨hy.1.le,hy.2.le⟩
  have hfx : 0 < f x := hpos x ⟨hx.1.le,hx.2⟩
  have hfy : 0 < f y := hpos y ⟨hy.1.le,hy.2⟩
  let m := w.1.toNat
  let n := (-w.2).toNat
  have hm : (m:ℤ) = w.1 := Int.toNat_of_nonneg hw1.le
  have hn : (n:ℤ) = -w.2 := Int.toNat_of_nonneg (by omega)
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  let k : ℤ := -v.2 * w.1
  let l : ℤ := -v.1 * w.2
  let r := Real.sqrt (x / Real.pi)
  let s := Real.sqrt (y / Real.pi)
  let R := Real.sqrt (f x / Real.pi)
  let S := Real.sqrt (f y / Real.pi)
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos hx.1 Real.pi_pos)
  have hs : 0 < s := Real.sqrt_pos.2 (div_pos hy.1 Real.pi_pos)
  have hR : 0 < R := Real.sqrt_pos.2 (div_pos hfx Real.pi_pos)
  have hS : 0 < S := Real.sqrt_pos.2 (div_pos hfy Real.pi_pos)
  let A : ℂ := ((r/s:ℝ):ℂ)^m * phase ((m:ℝ)*(α.1-β.1))
  let B : ℂ := ((R/S:ℝ):ℂ)^n * phase ((n:ℝ)*(α.2-β.2))
  have hA : ‖A‖ = (r/s)^m := amp_norm _ _ _ _ hr.le hs.le
  have hB : ‖B‖ = (R/S)^n := amp_norm _ _ _ _ hR.le hS.le
  have hg : meridianMap f y w β ∘ orbit f x v α = (fun t => A * E k t - B * E l t) := by
    funext t
    change ((r:ℂ)*phase (α.1-(v.2:ℝ)*t)/((s:ℂ)*phase β.1))^m -
      ((R:ℂ)*phase (α.2+(v.1:ℝ)*t)/((S:ℂ)*phase β.2))^n = _
    rw [show α.1-(v.2:ℝ)*t = α.1+((-v.2:ℤ):ℝ)*t by push_cast; ring]
    rw [ratio_pow, ratio_pow, hm, hn]
    unfold A B k l
    ring_nf
  have horder (u z : ℝ) (hu : u ∈ Ioo 0 a) (hz : z ∈ Ioo 0 a) (huz : u < z) :
      f z < f u := by
    have h1 := hconv.slope_mono_adjacent (x := u) (y := z) (z := a)
      (show u ∈ Icc 0 a from ⟨hu.1.le,hu.2.le⟩) (show a ∈ Icc 0 a from ⟨ha.le,le_rfl⟩) huz hz.2
    rw [ha0] at h1
    have hpz := hpos z ⟨hz.1.le,hz.2⟩
    have h2 : (0-f z)/(a-z) < 0 := div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hz.2)
    exact sub_neg.mp (by simpa using (div_lt_iff₀ (sub_pos.mpr huz)).mp (h1.trans_lt h2))
  have hle (h : x < y) : l ≤ k := by
    have h1 := (hconv.le_slope_of_hasDerivAt hx' hy' h hvd).trans
      (hconv.slope_le_of_hasDerivAt hx' hy' h hwd)
    have h2 := (div_le_div_iff₀ (show 0 < (v.1:ℝ) by exact_mod_cast hv1)
      (show 0 < (w.1:ℝ) by exact_mod_cast hw1)).mp h1
    exact_mod_cast (show -(v.1:ℝ)*(w.2:ℝ) ≤ -(v.2:ℝ)*(w.1:ℝ) by nlinarith)
  have hge (h : y < x) : k ≤ l := by
    have h1 := (hconv.le_slope_of_hasDerivAt hy' hx' h hwd).trans
      (hconv.slope_le_of_hasDerivAt hy' hx' h hvd)
    have h2 := (div_le_div_iff₀ (show 0 < (w.1:ℝ) by exact_mod_cast hw1)
      (show 0 < (v.1:ℝ) by exact_mod_cast hv1)).mp h1
    exact_mod_cast (show -(v.2:ℝ)*(w.1:ℝ) ≤ -(v.1:ℝ)*(w.2:ℝ) by nlinarith)
  unfold linking
  rw [hg]
  change winding _ = ((min l k : ℤ):ℝ)
  rcases lt_trichotomy x y with h|h|h
  · have hrs : r < s := Real.sqrt_lt_sqrt (div_nonneg hx.1.le Real.pi_pos.le) (div_lt_div_of_pos_right h Real.pi_pos)
    have hSR : S < R := Real.sqrt_lt_sqrt (div_nonneg hfy.le Real.pi_pos.le) (div_lt_div_of_pos_right (horder x y hx hy h) Real.pi_pos)
    have hAB : ‖A‖ < ‖-B‖ := by
      rw [norm_neg,hA,hB]
      exact (pow_lt_one₀ (div_nonneg hr.le hs.le) ((div_lt_one hs).2 hrs) hm0).trans
        (one_lt_pow₀ ((one_lt_div hS).2 hSR) hn0)
    rw [min_eq_left (hle h)]
    convert wind_sum (-B) A l k (by simpa using hAB) using 1
    congr 1
    funext t
    ring
  · have hkl : k = l := by
      have he : (v.2:ℝ)/(v.1:ℝ) = (w.2:ℝ)/(w.1:ℝ) := by
        rw [h] at hvd
        exact hvd.unique hwd
      have he' := (div_eq_div_iff (show (v.1:ℝ) ≠ 0 by exact_mod_cast hv1.ne')
        (show (w.1:ℝ) ≠ 0 by exact_mod_cast hw1.ne')).mp he
      exact_mod_cast (show -(v.2:ℝ)*(w.1:ℝ) = -(v.1:ℝ)*(w.2:ℝ) by nlinarith)
    have hrs : r = s := by simp [r,s,h]
    have hRS : R = S := by simp [R,S,h]
    have hne : A-B ≠ 0 := by
      intro he
      have he' : phase (α.1-β.1)^m = phase (α.2-β.2)^n := by
        have := sub_eq_zero.mp he
        simpa [A,B,hrs,hRS,hs.ne',hS.ne',← ph_pow] using this
      have hc : Nat.Coprime m n := by
        have hm' : m = w.1.natAbs := by omega
        have hn' : n = w.2.natAbs := by omega
        simpa [hm',hn'] using hwc
      obtain ⟨t,ht1,ht2⟩ := phase_kernel _ _ _ _ hm0 hn0 hc he'
      have hmR : (m:ℝ) = (w.1:ℝ) := by exact_mod_cast hm
      have hnR : (n:ℝ) = -(w.2:ℝ) := by exact_mod_cast hn
      rw [hnR] at ht1
      rw [hmR] at ht2
      have h1 : phase α.1 = phase (β.1-(w.2:ℝ)*t) := by
        rw [sub_eq_add_neg, ← neg_mul, ph_add, ← ht1, ← ph_add]
        congr 1
        ring
      have h2 : phase α.2 = phase (β.2+(w.1:ℝ)*t) := by
        rw [ph_add, ← ht2, ← ph_add]
        congr 1
        ring
      have heq : orbit f x v α 0 = orbit f y w β t := by
        simp [orbit,h,h1,h2]
      exact Set.disjoint_left.mp hdis (Set.mem_range_self 0) ⟨t,heq.symm⟩
    rw [hkl,min_self]
    convert wind_single (A-B) l hne using 1
    congr 1
    funext t
    ring
  · have hsr : s < r := Real.sqrt_lt_sqrt (div_nonneg hy.1.le Real.pi_pos.le) (div_lt_div_of_pos_right h Real.pi_pos)
    have hRS : R < S := Real.sqrt_lt_sqrt (div_nonneg hfx.le Real.pi_pos.le) (div_lt_div_of_pos_right (horder y x hy hx h) Real.pi_pos)
    have hBA : ‖-B‖ < ‖A‖ := by
      rw [norm_neg,hA,hB]
      exact (pow_lt_one₀ (div_nonneg hR.le hS.le) ((div_lt_one hS).2 hRS) hn0).trans
        (one_lt_pow₀ ((one_lt_div hs).2 hsr) hm0)
    rw [min_eq_right (hge h)]
    convert wind_sum A (-B) k l hBA using 1
    congr 1
    funext t
    ring
