import OMAStatements.S_mo_412411

/-!
The Bernoulli Fourier series for the second Bernoulli polynomial, minus its even terms,
gives the triangular-wave series that realizes the left flux. The first derivatives
converge uniformly on the closed rectangle. Higher derivatives in the interior gain
exponential decay. Each mode has its largest absolute value at the top-left corner.

For uniqueness perturb the difference of two solutions by a positive multiple of
2(y−2)²−(x−1)². Its strict positive Laplacian rules out an interior maximum and the inward
derivatives rule out maxima on the three Neumann edges. Let the perturbation tend to zero.
-/
section
noncomputable section
open Set Real Filter Topology
namespace OMA.S_mo_412411

def coeff (q : ℝ) (n : ℕ) := 1/(n:ℝ)^2 * Real.cos (2*π*n*q)
def bern (q : ℝ) := π^2*(q^2-q+1/6)

lemma full_cos {q : ℝ} (hq : q ∈ Icc 0 1) : HasSum (coeff q) (bern q) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hq
  convert! h using 1
  unfold bern
  norm_num [Polynomial.bernoulli, Finset.sum_range_succ, bernoulli_zero, bernoulli_one,
    bernoulli_two, Nat.factorial, Polynomial.eval_map]
  ring

lemma odd_cos {q : ℝ} (hq : q ∈ Icc 0 (1/2)) :
    HasSum (fun n : ℕ ↦ coeff q (2*n+1)) (bern q - bern (2*q)/4) := by
  have hu := full_cos (q := q) ⟨hq.1, by linarith [hq.2]⟩
  have hv := full_cos (q := 2*q) ⟨by linarith [hq.1],by linarith [hq.2]⟩
  have he : HasSum (fun n : ℕ ↦ coeff q (2*n)) (bern (2*q)/4) := by
    convert! hv.mul_left (1/4) using 1
    · ext n
      unfold coeff
      push_cast
      ring_nf
    · ring
  have ho : Summable (fun n : ℕ ↦ coeff q (2*n+1)) :=
    hu.summable.comp_injective (fun a b h ↦ by change 2*a+1=2*b+1 at h; omega)
  have hs := (he.even_add_odd ho.hasSum).unique hu
  convert ho.hasSum using 1
  linarith

lemma left_flux (y : ℝ) (hy : y ∈ Icc 0 1) :
    HasSum (fun n : ℕ ↦ 2 / (freq n)^2 * Real.cos (freq n*(1-y))) y := by
  let q := (1-y)/4
  have hq : q ∈ Icc 0 (1/2) := ⟨by dsimp [q]; linarith [hy.2], by dsimp [q]; linarith [hy.1]⟩
  have h := (odd_cos hq).mul_left (8/π^2)
  convert! h using 1
  · ext n
    unfold freq coeff
    dsimp [q]
    push_cast
    rw [show π * (2 * (n:ℝ) + 1) / 2 * (1-y) = 2*π*(2*(n:ℝ)+1)*((1-y)/4) by ring]
    field_simp <;> ring
  · unfold bern
    dsimp [q]
    field_simp
    ring

end OMA.S_mo_412411
end

section
noncomputable section
open Set Real Filter Topology
namespace OMA.S_mo_412411

def dx (n : ℕ) (x y : ℝ) :=
  amp n/(freq n)^2 * (lobeR n x-lobeL n x) * cos (phase n y)
def dy (n : ℕ) (x y : ℝ) :=
  amp n/(freq n)^2 * (lobeL n x+lobeR n x) * sin (phase n y)
def dxx (n : ℕ) (x y : ℝ) :=
  amp n/freq n * (lobeL n x+lobeR n x) * cos (phase n y)
lemma freq_lower (n : ℕ) : (n:ℝ)+1 ≤ freq n := by
  unfold freq
  nlinarith [Real.pi_gt_three, mul_nonneg (show 0 ≤ π-1 by linarith [Real.pi_gt_three]) (Nat.cast_nonneg (α := ℝ) n)]
lemma one_le_freq (n : ℕ) : 1 ≤ freq n := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (n:ℝ)+1) (freq_lower n)
lemma freq_pos (n : ℕ) : 0 < freq n := lt_of_lt_of_le zero_lt_one (one_le_freq n)

lemma amp_bounds (n : ℕ) : 0 < amp n ∧ amp n ≤ 4 := by
  have he : exp (-4*freq n) ≤ 1/2 := by
    rw [show -4*freq n = -(4*freq n) by ring, exp_neg, ← one_div, div_le_div_iff₀ (exp_pos _) (by norm_num : (0:ℝ)<2)]
    linarith [Real.add_one_le_exp (4*freq n),one_le_freq n]
  unfold amp
  have hd : 0 < 1 - exp (-4*freq n) := by linarith
  exact ⟨by positivity,(div_le_iff₀ hd).2 (by linarith)⟩

lemma lobes_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (lobeL n) (-freq n * lobeL n x) x ∧
    HasDerivAt (lobeR n) (freq n * lobeR n x) x := by
  constructor
  · convert! (((hasDerivAt_id x).const_mul (-freq n)).exp) using 1 <;> simp [lobeL] <;> ring
  · convert! ((((hasDerivAt_id x).const_sub 4).const_mul (-freq n)).exp) using 1 <;> simp [lobeR] <;> ring

lemma phase_deriv (n : ℕ) (y : ℝ) : HasDerivAt (phase n) (-freq n) y := by
  convert! (((hasDerivAt_id y).const_sub 1).const_mul (freq n)) using 1 <;> simp [phase]

lemma mode_x (n : ℕ) (x y : ℝ) : HasDerivAt (fun t ↦ mode n t y) (dx n x y) x := by
  obtain ⟨hl,hr⟩ := lobes_deriv n x
  convert! (((hl.add hr).const_mul _).mul_const (cos (phase n y))) using 1
  unfold dx
  field_simp [ne_of_gt (freq_pos n)] <;> ring

lemma mode_y (n : ℕ) (x y : ℝ) : HasDerivAt (mode n x) (dy n x y) y := by
  convert! ((phase_deriv n y).cos.const_mul (amp n/(freq n)^3 * (lobeL n x+lobeR n x))) using 1
  unfold dy
  field_simp [ne_of_gt (freq_pos n)] <;> ring

lemma dx_x (n : ℕ) (x y : ℝ) : HasDerivAt (fun t ↦ dx n t y) (dxx n x y) x := by
  obtain ⟨hl,hr⟩ := lobes_deriv n x
  convert! (((hr.sub hl).const_mul _).mul_const (cos (phase n y))) using 1
  unfold dxx
  field_simp [ne_of_gt (freq_pos n)] <;> ring

lemma dy_y (n : ℕ) (x y : ℝ) : HasDerivAt (dy n x) (-dxx n x y) y := by
  convert! ((phase_deriv n y).sin.const_mul (amp n/(freq n)^2 * (lobeL n x+lobeR n x))) using 1
  unfold dxx
  field_simp [ne_of_gt (freq_pos n)] <;> ring

end OMA.S_mo_412411
end

section
noncomputable section
open Set Real Filter Topology
namespace OMA.S_mo_412411

def major (n : ℕ) := 8 / (freq n)^2

lemma sum_major : Summable major := by
  have hs : Summable (fun n : ℕ ↦ 1/((n:ℝ)+1)^2) := by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective (show Function.Injective (fun n : ℕ ↦ n+1) from Nat.succ_injective)
  apply Summable.of_norm_bounded (hs.mul_left 8)
  intro n
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold major; positivity)]
  unfold major
  rw [mul_one_div]
  gcongr
  exact freq_lower n

lemma lobes_bound (n : ℕ) {x a : ℝ} (hx : a ≤ x) (hx' : x ≤ 4-a) :
    lobeL n x ≤ exp (-freq n*a) ∧ lobeR n x ≤ exp (-freq n*a) := by
  have hk := freq_pos n
  constructor <;> apply Real.exp_le_exp.mpr <;> nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hx),mul_nonneg hk.le (sub_nonneg.mpr hx')]

lemma terms_bound (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 4) (y : ℝ) :
    ‖mode n x y‖ ≤ major n ∧ ‖dx n x y‖ ≤ major n ∧ ‖dy n x y‖ ≤ major n := by
  have hk := freq_pos n
  have h1 := one_le_freq n
  obtain ⟨ha, hb⟩ := amp_bounds n
  have hl : 0 < lobeL n x := exp_pos _
  have hr : 0 < lobeR n x := exp_pos _
  obtain ⟨hL,hR⟩ := lobes_bound n (a := 0) hx.1 (by simpa using hx.2)
  simp only [mul_zero, exp_zero] at hL hR
  have hsum : |lobeL n x + lobeR n x| ≤ 2 := by rw [abs_of_pos (by positivity)]; linarith
  have hdiff : |lobeR n x - lobeL n x| ≤ 2 := (abs_le).2 ⟨by linarith,by linarith⟩
  have hcoeff (p : ℕ) (hp : 2 ≤ p) : |amp n / (freq n)^p| ≤ 4/(freq n)^2 := by
    rw [abs_of_pos (by positivity)]
    gcongr
  have bound (a b c : ℝ) (haa : |a| ≤ 4/(freq n)^2) (hbb : |b| ≤ 2) (hcc : |c| ≤ 1) :
      ‖a*b*c‖ ≤ major n := by
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    calc
      _ ≤ 4/(freq n)^2 * 2 * 1 := by gcongr
      _ = _ := by unfold major; ring
  exact ⟨bound _ _ _ (hcoeff 3 (by decide)) hsum (abs_cos_le_one _),
         bound _ _ _ (hcoeff 2 (by decide)) hdiff (abs_cos_le_one _),
         bound _ _ _ (hcoeff 2 (by decide)) hsum (abs_sin_le_one _)⟩

def tailBound (a : ℝ) (n : ℕ) := 8*(exp (-a))^n

lemma tail_summable {a : ℝ} (ha : 0 < a) : Summable (tailBound a) :=
  (summable_geometric_of_lt_one (exp_pos (-a)).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))).mul_left 8

lemma second_bound (n : ℕ) {a x : ℝ} (ha : 0 ≤ a) (hx : a ≤ x) (hr : x ≤ 4-a) (y : ℝ) :
    ‖dxx n x y‖ ≤ tailBound a n := by
  obtain ⟨hL,hR⟩ := lobes_bound n hx hr
  have he : exp (-freq n*a) ≤ (exp (-a))^n := by
    rw [←Real.exp_nat_mul];apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg ha (show 0 ≤ freq n-(n:ℝ) by linarith [freq_lower n])]
  have hk := freq_pos n
  obtain ⟨hp,hb⟩ := amp_bounds n
  have hc : |amp n/freq n| ≤ 4 := by
    rw [abs_of_pos (by positivity),div_le_iff₀ hk]
    linarith [one_le_freq n]
  have hl : 0 < lobeL n x := exp_pos _
  have hrr : 0 < lobeR n x := exp_pos _
  unfold dxx tailBound
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (add_pos hl hrr)]
  calc
    _ ≤ 4 * ((exp (-a))^n+(exp (-a))^n) * 1 := by
      gcongr
      · exact hL.trans he
      · exact hR.trans he
      · exact abs_cos_le_one _
    _ = _ := by ring

end OMA.S_mo_412411
end

section
noncomputable section
open Set Real Filter Topology
namespace OMA.S_mo_412411

lemma sum_mode {x : ℝ} (hx : x ∈ Icc 0 4) (y : ℝ) : Summable (fun n ↦ mode n x y) :=
  .of_norm_bounded sum_major (fun n ↦ (terms_bound n hx y).1)
lemma sum_dx {x : ℝ} (hx : x ∈ Icc 0 4) (y : ℝ) : Summable (fun n ↦ dx n x y) :=
  .of_norm_bounded sum_major (fun n ↦ (terms_bound n hx y).2.1)
lemma sum_dy {x : ℝ} (hx : x ∈ Icc 0 4) (y : ℝ) : Summable (fun n ↦ dy n x y) :=
  .of_norm_bounded sum_major (fun n ↦ (terms_bound n hx y).2.2)

lemma potential_cont : ContinuousOn (fun p : ℝ × ℝ ↦ potential p.1 p.2) (Icc 0 4 ×ˢ univ) := by
  apply continuousOn_tsum (u := major) _ sum_major
  · intro n p hp; exact (terms_bound n hp.1 p.2).1
  · intro n; unfold mode phase lobeL lobeR; fun_prop

lemma partial_x {x : ℝ} (hx : x ∈ Ioo 0 4) (y : ℝ) :
    HasDerivAt (fun t ↦ potential t y) (∑' n, dx n x y) x :=
  hasDerivAt_tsum_of_isPreconnected sum_major isOpen_Ioo isPreconnected_Ioo
    (fun n t _ ↦ mode_x n t y) (fun n t ht ↦ (terms_bound n (Ioo_subset_Icc_self ht) y).2.1)
    hx (sum_mode (Ioo_subset_Icc_self hx) y) hx

lemma partial_y {x : ℝ} (hx : x ∈ Icc 0 4) (y : ℝ) :
    HasDerivAt (potential x) (∑' n, dy n x y) y :=
  hasDerivAt_tsum sum_major (fun n t ↦ mode_y n x t) (fun n t ↦ (terms_bound n hx t).2.2)
    (sum_mode hx y) y

lemma partial_x_left (y : ℝ) :
    HasDerivWithinAt (fun t ↦ potential t y) (∑' n, dx n 0 y) (Ici 0) 0 := by
  have hc : ContinuousOn (fun x : ℝ ↦ ∑' n, dx n x y) (Icc 0 4) := by
    apply continuousOn_tsum (u := major) _ sum_major
    · intro n t ht; exact (terms_bound n ht y).2.1
    · intro n; unfold dx lobeL lobeR; fun_prop
  have hv : ContinuousOn (fun x : ℝ ↦ potential x y) (Icc 0 4) :=
    potential_cont.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht ↦ ⟨ht,mem_univ _⟩)
  have hzero : (0:ℝ) ∈ Icc 0 4 := ⟨le_rfl,by norm_num⟩
  have hn : Ioo (0:ℝ) 4 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by norm_num)
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo 0 4)
  · intro t ht; exact (partial_x ht y).differentiableAt.differentiableWithinAt
  · exact (hv 0 hzero).mono Ioo_subset_Icc_self
  · exact hn
  · have ht : Tendsto (fun x : ℝ ↦ ∑' n, dx n x y) (𝓝[>] 0) (𝓝 (∑' n, dx n 0 y)) :=
      (hc 0 hzero).tendsto.mono_left (nhdsWithin_le_of_mem (mem_of_superset hn Ioo_subset_Icc_self))
    apply ht.congr'
    filter_upwards [hn] with t h
    exact (partial_x h y).deriv.symm

lemma partial_xx {x : ℝ} (hx : x ∈ Ioo 0 2) (y : ℝ) :
    HasDerivAt (fun t ↦ deriv (fun s ↦ potential s y) t) (∑' n, dxx n x y) x := by
  let a := x/2
  have ha : 0 < a := by dsimp [a]; linarith [hx.1]
  have ht : x ∈ Ioo a (4-a) := ⟨by dsimp [a];linarith [hx.1], by dsimp [a];linarith [hx.2]⟩
  have hc := hasDerivAt_tsum_of_isPreconnected (tail_summable ha) isOpen_Ioo isPreconnected_Ioo
    (fun n t (_ : t ∈ Ioo a (4-a)) ↦ dx_x n t y)
    (fun n t h ↦ second_bound n ha.le h.1.le h.2.le y) ht
    (sum_dx ⟨hx.1.le,by linarith [hx.2]⟩ y) ht
  apply hc.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with t h
  exact (partial_x ⟨ha.trans h.1,by linarith [h.2]⟩ y).deriv

lemma partial_yy {x : ℝ} (hx : x ∈ Ioo 0 2) (y : ℝ) :
    HasDerivAt (deriv (potential x)) (-(∑' n, dxx n x y)) y := by
  let a := x/2
  have ha : 0 < a := by dsimp [a]; linarith [hx.1]
  have hxa : a ≤ x := by dsimp [a]; linarith [hx.1]
  have hxb : x ≤ 4-a := by dsimp [a]; linarith [hx.2]
  have hc := hasDerivAt_tsum (tail_summable ha) (fun n t ↦ dy_y n x t)
    (fun n t ↦ by simpa using second_bound n ha.le hxa hxb t)
    (sum_dy ⟨hx.1.le,by linarith [hx.2]⟩ y) y
  rw [tsum_neg] at hc
  apply hc.congr_of_eventuallyEq
  exact Eventually.of_forall (fun t ↦ (partial_y ⟨hx.1.le,by linarith [hx.2]⟩ t).deriv)

end OMA.S_mo_412411
end

section
noncomputable section
open Set Real Filter Topology
namespace OMA.S_mo_412411

lemma den_pos (n : ℕ) : 0 < 1-exp (-4*freq n) := by
  have hk := freq_pos n
  have h := Real.exp_lt_one_iff.mpr (by linarith : -4*freq n < 0)
  linarith

lemma zero_bottom (x : ℝ) : potential x 0 = 0 := by
  have hc (n : ℕ) : cos (freq n) = 0 := by
    rw [show freq n = (n:ℝ)*π + π/2 by unfold freq; ring, Real.cos_add]
    simp
  unfold potential
  simp [mode,phase,hc]

lemma right_face (y : ℝ) : HasDerivAt (fun x ↦ potential x y) 0 2 := by
  have h := partial_x (x := 2) (by constructor <;> norm_num) y
  simpa [dx,lobeL,lobeR, show (4:ℝ)-2=2 by norm_num] using h

lemma top_face {x : ℝ} (hx : x ∈ Icc 0 2) : HasDerivAt (potential x) 0 1 := by
  simpa [dy,phase] using partial_y (show x ∈ Icc 0 4 from ⟨hx.1,by linarith [hx.2]⟩) 1

lemma left_face {y : ℝ} (hy : y ∈ Icc 0 1) :
    HasDerivWithinAt (fun x ↦ potential x y) (-y) (Ici 0) 0 := by
  have h (n : ℕ) : dx n 0 y = -(2 / (freq n)^2 * cos (freq n*(1-y))) := by
    simp only [dx,lobeL,lobeR,phase, mul_zero,exp_zero,sub_zero,amp]
    rw [show -freq n * 4 = -4 * freq n by ring]
    have hd := (den_pos n).ne'
    generalize he : exp (-4*freq n) = q at hd ⊢
    field_simp [hd,(freq_pos n).ne'] <;> ring
  simpa only [h,tsum_neg,(left_flux y hy).tsum_eq] using partial_x_left y

lemma corner_mode (n : ℕ) : mode n 0 1 =
    2/(freq n)^3 * ((1+exp (-4*freq n))/(1-exp (-4*freq n))) := by
  simp only [mode,phase,lobeL,lobeR,amp,sub_self,mul_zero,Real.cos_zero,mul_one,exp_zero,sub_zero]
  rw [show -(freq n)*4 = -4*freq n by ring]
  ring

lemma dominates (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 4) (y : ℝ) :
    |mode n x y| ≤ mode n 0 1 := by
  have hk := freq_pos n
  have ha := (amp_bounds n).1
  have hl : 0 < lobeL n x := exp_pos _
  have hr : 0 < lobeR n x := exp_pos _
  obtain ⟨hL,hR⟩ := lobes_bound n (a := 0) hx.1 (by simpa using hx.2)
  simp only [mul_zero,exp_zero] at hL hR
  have hprod : lobeL n x * lobeR n x = exp (-4*freq n) := by
    unfold lobeL lobeR
    rw [←Real.exp_add];congr 1;ring
  have hs : (lobeL n x+lobeR n x) ≤ 1+exp (-4*freq n) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hR)]
  have hcorner : mode n 0 1 = amp n/(freq n)^3*(1+exp (-4*freq n)) := by
    simp [mode,lobeL,lobeR,phase,mul_comm]
  rw [hcorner]
  unfold mode
  rw [abs_mul,abs_mul,abs_of_pos (by positivity),abs_of_pos (add_pos hl hr)]
  calc
    _ ≤ amp n/(freq n)^3*(1+exp (-4*freq n))*1 := by gcongr; exact abs_cos_le_one _
    _ = _ := mul_one _

lemma maximum {x : ℝ} (hx : x ∈ Icc 0 2) (y : ℝ) : potential x y ≤ potential 0 1 := by
  apply Summable.tsum_le_tsum (fun n ↦ (le_abs_self _).trans (dominates n ⟨hx.1,by linarith [hx.2]⟩ y))
    (sum_mode ⟨hx.1,by linarith [hx.2]⟩ y) (sum_mode ⟨le_rfl,by norm_num⟩ 1)

end OMA.S_mo_412411
end

section
noncomputable section
open Set Real Filter Topology Finset
namespace OMA.S_mo_412411

def remBound (N : ℕ) := 16/((N:ℝ)+1)^2

lemma rem_nonneg (N : ℕ) : 0 ≤ remBound N := by unfold remBound; positivity

lemma corner_pos (n : ℕ) : 0 ≤ mode n 0 1 := by
  rw [corner_mode]
  have hd := den_pos n
  have hk := freq_pos n
  positivity

lemma corner_step (n : ℕ) : mode n 0 1 ≤ remBound n-remBound (n+1) := by
  have hk := freq_pos n
  obtain ⟨ha,hA⟩ := amp_bounds n
  have hb := (lobes_bound n (x := 0) (a := 0) (by norm_num) (by norm_num)).2
  simp only [mul_zero,exp_zero] at hb
  have hm : mode n 0 1 = amp n/(freq n)^3*(1+lobeR n 0) := by simp [mode,phase,lobeL]
  calc
    mode n 0 1 ≤ 4/((n:ℝ)+1)^3*(1+1) := by
      rw [hm]
      have hp : 0 < lobeR n 0 := exp_pos _
      gcongr
      exact freq_lower n
    _ ≤ _ := by
      unfold remBound
      push_cast
      have hp : 0 < (n:ℝ)+1 := by positivity
      have hp' : 0 < (n:ℝ)+1+1 := by positivity
      field_simp
      nlinarith [sq_nonneg (n:ℝ), Nat.cast_nonneg (α := ℝ) n]

lemma truncation (N : ℕ) :
    let S := ∑ n ∈ range N, mode n 0 1
    S ≤ potential 0 1 ∧ potential 0 1 ≤ S + remBound N := by
  have hs := sum_mode (x := 0) ⟨le_rfl,by norm_num⟩ 1
  refine ⟨hs.sum_le_tsum _ (fun n _ ↦ corner_pos n), ?_⟩
  change (∑' n, mode n 0 1) ≤ _
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop N] with m hm
  suffices H : (∑ n ∈ range m,mode n 0 1) + remBound m ≤
      (∑ n ∈ range N,mode n 0 1) + remBound N by linarith [rem_nonneg m]
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [sum_range_succ]
    linarith [corner_step m]

end OMA.S_mo_412411
end

section
noncomputable section
open Set Real Filter Topology
namespace OMA.S_mo_412411

def extensionMode (n : ℕ) (z : ℂ) : ℂ :=
  ((amp n/(freq n)^3 : ℝ) : ℂ) * (Complex.exp (((-freq n:ℝ):ℂ)*(z-Complex.I)) +
    Complex.exp (((-freq n:ℝ):ℂ)*(4-(z-Complex.I))))

lemma complex_mode_bound (n : ℕ) (z : ℂ) (hx : z.re ∈ Icc 0 4) :
    ‖extensionMode n z‖ ≤ major n := by
  have hk := freq_pos n
  have h1 := one_le_freq n
  obtain ⟨ha,hA⟩ := amp_bounds n
  obtain ⟨hL,hR⟩ := lobes_bound n (a := 0) hx.1 (by simpa using hx.2)
  simp only [mul_zero,exp_zero] at hL hR
  have hpos : 0 ≤ lobeL n z.re+lobeR n z.re := add_nonneg (exp_pos _).le (exp_pos _).le
  have hc : amp n/(freq n)^3 ≤ 4/(freq n)^2 := by gcongr <;> norm_num
  unfold extensionMode
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  calc
    _ ≤ amp n/(freq n)^3 * (lobeL n z.re + lobeR n z.re) := by
      gcongr
      exact (norm_add_le _ _).trans_eq (by simp [Complex.norm_exp,Complex.re_ofReal_mul,lobeL,lobeR])
    _ ≤ 4/(freq n)^2 * (1+1) := by gcongr
    _ = _ := by unfold major;ring

lemma real_part_mode (n : ℕ) (z : ℂ) :
    (extensionMode n z).re = mode n z.re z.im := by
  simp only [extensionMode, Complex.re_ofReal_mul, Complex.add_re,Complex.exp_re,
    Complex.im_ofReal_mul,Complex.sub_im,Complex.I_im,Complex.sub_re,Complex.I_re,sub_zero]
  simp [mode,phase,lobeL,lobeR,show -freq n*(z.im-1)=freq n*(1-z.im) by ring,
    show -freq n*(1-z.im)=-(freq n*(1-z.im)) by ring]
  ring

lemma analytic_extension : ∃ F : ℂ → ℂ,
    DifferentiableOn ℂ F {z | z.re ∈ Ioo 0 4} ∧
    ∀ z : ℂ, z.re ∈ Icc 0 4 → (F z).re = potential z.re z.im := by
  refine ⟨fun z ↦ ∑' n, extensionMode n z, ?_, ?_⟩
  · apply Complex.differentiableOn_tsum_of_summable_norm sum_major
    · intro n; unfold extensionMode;fun_prop
    · exact isOpen_Ioo.preimage Complex.continuous_re
    · intro n z hz;exact complex_mode_bound n z (Ioo_subset_Icc_self hz)
  · intro z hz
    have hs : Summable (fun n ↦ extensionMode n z) := .of_norm_bounded sum_major (fun n ↦ complex_mode_bound n z hz)
    calc
      _ = ∑' n, (extensionMode n z).re := Complex.reCLM.map_tsum hs
      _ = _ := tsum_congr (fun n ↦ real_part_mode n z)

end OMA.S_mo_412411
end

section
noncomputable section
open Set Real Filter Topology
namespace OMA.S_mo_412411

lemma SecondAt.sub {f g : ℝ → ℝ} {a b c : ℝ} (h : SecondAt f a b) (k : SecondAt g a c) :
    SecondAt (fun t ↦ f t-g t) a (b-c) := by
  obtain ⟨F,hF,hF'⟩ := h; obtain ⟨G,hG,hG'⟩ := k
  exact ⟨fun t ↦ F t-G t,(hF.and hG).mono (fun _ h ↦ h.1.sub h.2),hF'.sub hG'⟩

lemma SecondAt.add {f g : ℝ → ℝ} {a b c : ℝ} (h : SecondAt f a b) (k : SecondAt g a c) :
    SecondAt (fun t ↦ f t+g t) a (b+c) := by
  obtain ⟨F,hF,hF'⟩ := h; obtain ⟨G,hG,hG'⟩ := k
  exact ⟨fun t ↦ F t+G t,(hF.and hG).mono (fun _ h ↦ h.1.add h.2),hF'.add hG'⟩

lemma SecondAt.at_max {f : ℝ → ℝ} {a b : ℝ} (h : SecondAt f a b) (hmax : IsLocalMax f a) :
    b ≤ 0 := by
  obtain ⟨D,hD,hd⟩ := h
  have he : deriv f =ᶠ[𝓝 a] D := hD.mono (fun _ h ↦ h.deriv)
  have hh : deriv (deriv f) a = b := he.deriv_eq.trans hd.deriv
  by_contra! hp
  have hmin := isLocalMin_of_deriv_deriv_pos (hh.symm ▸ hp) hmax.deriv_eq_zero hD.self_of_nhds.continuousAt
  have hc : f =ᶠ[𝓝 a] (fun _ ↦ f a) := (hmax.and hmin).mono (fun _ h ↦ le_antisymm h.1 h.2)
  have hz := hc.deriv.deriv_eq
  simp [hh] at hz
  linarith

lemma difference {u v : ℝ → ℝ → ℝ} {g : ℝ → ℝ} (h : Mixed u g) (k : Mixed v g) :
    Mixed (fun x y ↦ u x y-v x y) (fun _ ↦ 0) := by
  refine ⟨h.continuous.sub k.continuous,?_,?_,?_,?_,?_⟩
  · intro x hx y hy
    obtain ⟨b,hx',hy'⟩ := h.equation x hx y hy
    obtain ⟨c,kx',ky'⟩ := k.equation x hx y hy
    exact ⟨b-c,hx'.sub kx',by simpa only [neg_sub_neg, neg_sub] using hy'.sub ky'⟩
  · intro x hx;simp [h.bottom x hx,k.bottom x hx]
  · intro y hy;simpa [Pi.sub_def] using (h.left y hy).sub (k.left y hy)
  · intro y hy;simpa [Pi.sub_def] using (h.right y hy).sub (k.right y hy)
  · intro x hx;simpa [Pi.sub_def] using (h.top x hx).sub (k.top x hx)

def barrier (x y : ℝ) := 2*(y-2)^2 - (x-1)^2

lemma bar_x (ε x y : ℝ) : HasDerivAt (fun t ↦ ε*barrier t y) (-2*ε*(x-1)) x := by
  convert! ((((hasDerivAt_id x).sub_const 1).pow 2).const_sub (2*(y-2)^2) |>.const_mul ε) using 1
  simp;ring

lemma bar_y (ε x y : ℝ) : HasDerivAt (fun t ↦ ε*barrier x t) (4*ε*(y-2)) y := by
  convert! (((((hasDerivAt_id y).sub_const 2).pow 2).const_mul 2).sub_const ((x-1)^2) |>.const_mul ε) using 1
  simp;ring

lemma bar_xx (ε x y : ℝ) : SecondAt (fun t ↦ ε*barrier t y) x (-2*ε) := by
  exact ⟨_,Eventually.of_forall (fun t ↦ bar_x ε t y),by
    simpa using (((hasDerivAt_id x).sub_const 1).const_mul (-2*ε))⟩

lemma bar_yy (ε x y : ℝ) : SecondAt (fun t ↦ ε*barrier x t) y (4*ε) := by
  exact ⟨_,Eventually.of_forall (fun t ↦ bar_y ε x t),by
    simpa using (((hasDerivAt_id y).sub_const 2).const_mul (4*ε))⟩

lemma left_tangent : (1:ℝ) ∈ posTangentConeAt (Icc 0 2) 0 := by
  apply mem_posTangentConeAt_of_segment_subset
  rw [segment_eq_Icc (by norm_num : (0:ℝ) ≤ 0+1)]
  exact Icc_subset_Icc le_rfl (by norm_num)
lemma right_tangent : (-1:ℝ) ∈ posTangentConeAt (Icc 0 2) 2 := by
  apply mem_posTangentConeAt_of_segment_subset
  rw [segment_symm, segment_eq_Icc (by norm_num : (2:ℝ)+ -1 ≤ 2)]
  exact Icc_subset_Icc (by norm_num) le_rfl
lemma top_tangent : (-1:ℝ) ∈ posTangentConeAt (Icc 0 1) 1 := by
  apply mem_posTangentConeAt_of_segment_subset
  rw [segment_symm, segment_eq_Icc (by norm_num : (1:ℝ)+ -1 ≤ 1)]
  norm_num

end OMA.S_mo_412411
end

section
noncomputable section
open Set Real Filter Topology
namespace OMA.S_mo_412411

lemma homogeneous_nonpos {u : ℝ → ℝ → ℝ} (h : Mixed u (fun _ ↦ 0)) {x y : ℝ}
    (hx : x ∈ Icc 0 2) (hy : y ∈ Icc 0 1) : u x y ≤ 0 := by
  have bound (ε : ℝ) (hε : 0 < ε) : u x y + ε*barrier x y ≤ ε*8 := by
    let w (x y : ℝ) := u x y+ε*barrier x y
    have hc : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) box := by
      exact h.continuous.add (by unfold barrier; fun_prop)
    have hk : IsCompact box := isCompact_Icc.prod isCompact_Icc
    obtain ⟨⟨a,b⟩,hab,hmax⟩ := hk.exists_isMaxOn (show box.Nonempty from ⟨(x,y), hx, hy⟩) hc
    obtain ⟨ha,hb⟩ : a ∈ Icc 0 2 ∧ b ∈ Icc 0 1 := hab
    have mx : IsMaxOn (fun t ↦ w t b) (Icc 0 2) a := isMaxOn_iff.mpr
      (fun t ht ↦ isMaxOn_iff.mp hmax (t,b) ⟨ht,hb⟩)
    have my : IsMaxOn (w a) (Icc 0 1) b := isMaxOn_iff.mpr
      (fun t ht ↦ isMaxOn_iff.mp hmax (a,t) ⟨ha,ht⟩)
    have at_bottom : b=0 := by
      by_contra hbzero
      by_cases hleft : a=0
      · subst a
        have d := (h.left b hb).add (bar_x ε 0 b).hasDerivWithinAt
        have e := mx.localize.hasFDerivWithinAt_nonpos d.hasFDerivWithinAt left_tangent
        change (1:ℝ) * (0 + -2*ε*(0-1)) ≤ 0 at e
        linarith
      by_cases hright : a=2
      · subst a
        have d := (h.right b hb).add (bar_x ε 2 b).hasDerivWithinAt
        have e := mx.localize.hasFDerivWithinAt_nonpos d.hasFDerivWithinAt right_tangent
        change (-1:ℝ) * (0 + -2*ε*(2-1)) ≤ 0 at e
        linarith
      by_cases htop : b=1
      · subst b
        have d := (h.top a ha).add (bar_y ε a 1).hasDerivWithinAt
        have e := my.localize.hasFDerivWithinAt_nonpos d.hasFDerivWithinAt top_tangent
        change (-1:ℝ) * (0 + 4*ε*(1-2)) ≤ 0 at e
        linarith
      have ax : a ∈ Ioo 0 2 := ⟨lt_of_le_of_ne ha.1 (Ne.symm hleft), lt_of_le_of_ne ha.2 hright⟩
      have by' : b ∈ Ioo 0 1 := ⟨lt_of_le_of_ne hb.1 (Ne.symm hbzero), lt_of_le_of_ne hb.2 htop⟩
      obtain ⟨k,kx,ky⟩ := h.equation a ax b by'
      have dx := (kx.add (bar_xx ε a b)).at_max (mx.isLocalMax (Icc_mem_nhds ax.1 ax.2))
      have dy := (ky.add (bar_yy ε a b)).at_max (my.isLocalMax (Icc_mem_nhds by'.1 by'.2))
      linarith
    have v := isMaxOn_iff.mp hmax (x,y) ⟨hx,hy⟩
    change w x y ≤ w a b at v
    subst b
    apply v.trans
    change u a 0 + ε * barrier a 0 ≤ ε * 8
    rw [h.bottom a ha, zero_add]
    apply mul_le_mul_of_nonneg_left _ hε.le
    unfold barrier
    nlinarith [sq_nonneg (a-1)]
  have lim : Tendsto (fun ε : ℝ ↦ u x y + ε*barrier x y - ε*8) (𝓝[>] 0) (𝓝 (u x y)) := by
    have hh : Continuous (fun ε : ℝ ↦ u x y+ε*barrier x y-ε*8) := by fun_prop
    simpa using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply le_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with ε hε
  linarith [bound ε hε]

lemma unique {u v : ℝ → ℝ → ℝ} {g : ℝ → ℝ} (h : Mixed u g) (k : Mixed v g)
    {x y : ℝ} (hx : x ∈ Icc 0 2) (hy : y ∈ Icc 0 1) : u x y = v x y := by
  exact le_antisymm (sub_nonpos.mp (homogeneous_nonpos (difference h k) hx hy))
    (sub_nonpos.mp (homogeneous_nonpos (difference k h) hx hy))

end OMA.S_mo_412411
end

section
noncomputable section
open Set Real Filter Topology
namespace OMA.S_mo_412411

lemma solves : Mixed potential (fun y ↦ -y) := by
  refine ⟨potential_cont.mono (fun p hp ↦ ⟨⟨hp.1.1,by linarith [hp.1.2]⟩,mem_univ _⟩),
    ?_,fun x _ ↦ zero_bottom x,fun y h ↦ (left_face h).mono (fun _ hz ↦ hz.1),
    fun y _ ↦ (right_face y).hasDerivWithinAt,fun _ h ↦ (top_face h).hasDerivWithinAt⟩
  intro x hx y hy
  refine ⟨∑' n, dxx n x y, ⟨deriv (fun t ↦ potential t y), ?_,partial_xx hx y⟩,
    ⟨deriv (potential x),?_,partial_yy hx y⟩⟩
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact (partial_x ⟨ht.1,by linarith [ht.2]⟩ y).differentiableAt.hasDerivAt
  · exact Eventually.of_forall (fun t ↦ (partial_y ⟨hx.1.le,by linarith [hx.2]⟩ t).differentiableAt.hasDerivAt)

end OMA.S_mo_412411
end

open Set Real Filter Topology
open OMA.S_mo_412411 in
theorem OMA.solution : type_of% @OMA.S_mo_412411.main := by
  refine ⟨solves,fun _ h _ hx _ hy ↦ unique h solves hx hy,fun _ hx y _ ↦ sum_mode ⟨hx.1,by linarith [hx.2]⟩ y,
    analytic_extension,isMaxOn_iff.mpr (fun p hp ↦ maximum hp.1 p.2),tsum_congr corner_mode,truncation⟩
