import OMAReductions.R_mo_441947_R1

-- Adapted from the uniform upper-bound proof in statement PR #129176 by @strickvl,
-- as cited in reductions/mo-441947.R1.lean.

open Set Polynomial
open scoped Polynomial

namespace RealRootedTriangle

private lemma prod_roots_to_fin {α G : Type*} [CommMonoid G] (s : Multiset α) (f : α → G) :
    (s.map f).prod = ∏ i : Fin s.toList.length, f (s.toList.get i) := by
  rw [← Fin.prod_ofFn]
  change (s.map f).prod = (List.ofFn fun i : Fin s.toList.length => f s.toList[i.1]).prod
  rw [List.ofFn_getElem_eq_map]
  conv_lhs => rw [← s.coe_toList]
  rfl

/-- Factoring by the real roots with their multiplicities, then dividing each factor by
its value at zero, gives this normalized product on a zero-free base interval. -/
theorem normalized_factorization (p : ℝ[X]) (hs : p.Splits)
    (hpos : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < p.eval x) :
    ∃ n : ℕ, ∃ b : Fin n → ℝ, (∀ i, |b i| ≤ 1) ∧
      p = C (p.eval 0) * ∏ i, (1 + C (b i) * X) := by
  classical
  let r (i : Fin p.roots.toList.length) := p.roots.toList.get i
  have hroot (i) : p.IsRoot (r i) :=
    Polynomial.isRoot_of_mem_roots (Multiset.mem_toList.mp (List.get_mem ..))
  have hr (i) : 1 ≤ |r i| := by
    by_contra! h
    exact (hpos (r i) (abs_lt.mp h)).ne' (hroot i)
  have hn (i) : r i ≠ 0 := by
    intro hz
    have h := hr i
    norm_num [hz] at h
  refine ⟨_, fun i => -(r i)⁻¹, ?_, ?_⟩
  · intro i
    simpa [abs_inv] using (inv_le_one_of_one_le₀ (hr i))
  have hf (i) : (X - C (r i) : ℝ[X]) =
      C (-(r i)) * (1 + C (-(r i)⁻¹) * X) := by
    rw [mul_add,mul_one,← mul_assoc,← map_mul]
    simp [hn i]
    ring
  have h := hs.eq_prod_roots
  rw [prod_roots_to_fin] at h
  change p = _ * (∏ i, (X - C (r i))) at h
  simp_rw [hf] at h
  rw [Finset.prod_mul_distrib, ← mul_assoc, ← map_prod, ← map_mul] at h
  have hc := congrArg (fun q : ℝ[X] => q.eval 0) h
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,Polynomial.eval_add,
    Polynomial.eval_one,Polynomial.eval_X,mul_zero,add_zero,Finset.prod_const_one,mul_one] at hc
  rwa [← hc] at h

end RealRootedTriangle

open Set Metric
open scoped Polynomial

namespace RealRootedTriangle

theorem curvature_of_complex_bound (p : ℝ[X]) {M : ℝ}
    (hbound : ∀ z : ℂ, ‖z‖ ≤ 3 → ‖(p.map Complex.ofRealHom).eval z‖ ≤ M) :
    ∀ x ∈ Set.Icc (-2 : ℝ) 2, -(2*M) ≤ p.derivative.derivative.eval x := by
  intro x hx
  let q := p.map Complex.ofRealHom
  have hxb : ‖(x : ℂ)‖ ≤ 2 := by
    simpa [Real.norm_eq_abs, abs_le] using hx
  have hs : ∀ z ∈ sphere (x : ℂ) 1, ‖q.eval z‖ ≤ M := by
    intro z hz
    apply hbound
    have hd : ‖z-(x : ℂ)‖ = 1 := by simpa [mem_sphere, dist_eq_norm] using hz
    have := norm_add_le (z-(x : ℂ)) (x : ℂ)
    rw [sub_add_cancel] at this
    linarith
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    2 (by norm_num : (0 : ℝ) < 1) (f := fun z => q.eval z) q.differentiable.diffContOnCl hs
  have hd : iteratedDeriv 2 (fun z => q.eval z) (x : ℂ) = q.derivative.derivative.eval (x : ℂ) := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [show deriv (fun t => q.eval t) = fun t => q.derivative.eval t from funext fun t => q.deriv]
    exact q.derivative.deriv
  have he : q.derivative.derivative.eval (x : ℂ) = Complex.ofRealHom (p.derivative.derivative.eval x) := by
    change ((p.map Complex.ofRealHom).derivative.derivative).eval (Complex.ofRealHom x) = _
    rw [Polynomial.derivative_map,Polynomial.derivative_map, Polynomial.eval_map_apply]
  rw [hd, he] at hc
  simp [Real.norm_eq_abs, Nat.factorial] at hc
  exact (abs_le.mp hc).1

end RealRootedTriangle

open Set MeasureTheory
open scoped Interval Polynomial

namespace RealRootedTriangle

/-- Height of a triangle at distance s from its apex on a side of horizontal width w. -/
noncomputable def tentSide (w s : ℝ) : ℝ := if 0 < w then max 0 (1 - s / w) else 0

lemma tentSide_continuous (w : ℝ) : Continuous (tentSide w) := by
  unfold tentSide
  split <;> fun_prop

lemma tentSide_upper {w s : ℝ} (hw : w ≤ 2) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    tentSide w s ≤ 1 - s / 2 := by
  unfold tentSide
  split_ifs with hw'
  · apply max_le (by linarith)
    have hr : s / 2 ≤ s / w := div_le_div_of_nonneg_left hs hw' hw
    linarith
  · linarith

lemma polynomial_tangent_lower (p : ℝ[X]) {a x M : ℝ} (ha : a ∈ Set.Icc (-2 : ℝ) 2)
    (hx : x ∈ Set.Icc (-2 : ℝ) 2)
    (hcurv : ∀ t ∈ Set.Icc (-2 : ℝ) 2, -(2*M) ≤ p.derivative.derivative.eval t) :
    p.eval a + (x-a) * p.derivative.eval a - M * (x-a)^2 ≤ p.eval x := by
  by_cases hax : a = x
  · simp [hax]
  obtain ⟨y, hy, ht⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) (f := fun t => p.eval t) hax
      (by simpa using (p.contDiff_aeval (𝕜 := ℝ) _).contDiffOn)
  have hy' : y ∈ Set.Icc (-2 : ℝ) 2 :=
    (uIcc_subset_Icc ha hx) (Ioo_subset_Icc_self hy)
  have hder : iteratedDeriv 2 (fun t => p.eval t) y = p.derivative.derivative.eval y := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [show deriv (fun t => p.eval t) = fun t => p.derivative.eval t from funext fun t => p.deriv]
    exact p.derivative.deriv
  have hw := (uniqueDiffOn_uIcc hax) a left_mem_uIcc
  simp [taylorWithinEval_succ, iteratedDerivWithin_one, p.derivWithin hw, hder] at ht
  have hmul := mul_le_mul_of_nonneg_right (hcurv y hy') (sq_nonneg (x-a))
  nlinarith

lemma shoulder_excess (p : ℝ[X]) {a M δ w σ : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1)
    (hap : 1 ≤ p.eval a) (hw : w ≤ 2) (_hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hM : 0 ≤ M)
    (hsmall : M * δ ≤ 1/4) (hsign : σ = 1 ∨ σ = -1)
    (hslope : 0 ≤ σ * p.derivative.eval a)
    (hcurv : ∀ t ∈ Set.Icc (-2 : ℝ) 2, -(2*M) ≤ p.derivative.derivative.eval t) :
    ∀ s ∈ Set.Icc 0 δ, s/4 ≤ p.eval (a + σ*s) - tentSide w s := by
  intro s hs
  have hs1 : s ≤ 1 := hs.2.trans hδ'
  have hx : a + σ*s ∈ Set.Icc (-2 : ℝ) 2 := by
    rcases hsign with h | h <;> rw [h] <;> constructor <;> linarith [ha.1, ha.2, hs.1]
  have ht := polynomial_tangent_lower p (show a ∈ Set.Icc (-2 : ℝ) 2 by
    constructor <;> linarith [ha.1,ha.2]) hx hcurv
  have hp := mul_nonneg hs.1 hslope
  have hms : M*s ≤ 1/4 := (mul_le_mul_of_nonneg_left hs.2 hM).trans hsmall
  have hquad := mul_le_mul_of_nonneg_right hms hs.1
  have ht' := tentSide_upper hw hs.1 hs1
  rcases hsign with h | h <;> subst σ <;> nlinarith

lemma shoulder_excess_integral (p : ℝ[X]) {a M δ w σ : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1)
    (hap : 1 ≤ p.eval a) (hw : w ≤ 2) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hM : 0 ≤ M)
    (hsmall : M * δ ≤ 1/4) (hsign : σ = 1 ∨ σ = -1)
    (hslope : 0 ≤ σ * p.derivative.eval a)
    (hcurv : ∀ t ∈ Set.Icc (-2 : ℝ) 2, -(2*M) ≤ p.derivative.derivative.eval t) :
    δ^2/8 ≤ ∫ s in 0..δ, p.eval (a+σ*s) - tentSide w s := by
  have h := intervalIntegral.integral_mono_on (μ := volume) hδ
    (f := fun s : ℝ => s / 4) (g := fun s : ℝ => p.eval (a+σ*s) - tentSide w s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable ((by fun_prop : Continuous (fun s : ℝ => p.eval (a+σ*s))).sub
      (tentSide_continuous w)) _ _)
    (shoulder_excess p ha hap hw hδ hδ' hM hsmall hsign hslope hcurv)
  simp [intervalIntegral.integral_div, integral_id] at h
  linarith



lemma tentSide_integral {w D : ℝ} (hw : 0 ≤ w) (hD : w ≤ D) :
    (∫ s in 0..D, tentSide w s) = w/2 := by
  rcases hw.eq_or_lt with hw | hw
  · subst w
    simp [tentSide]
  have hint := fun (a b : ℝ) => (tentSide_continuous w).intervalIntegrable (μ := volume) a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 w) (hint w D)]
  have hzero : (∫ s in w..D, tentSide w s) = ∫ _s in w..D, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hD] at ht
    simp [tentSide,hw,max_eq_left (show 1-t/w ≤ 0 by
      have := (le_div_iff₀ hw).mpr (by simpa using ht.1 : (1 : ℝ)*w ≤ t)
      linarith)]
  have hline : (∫ s in 0..w, tentSide w s) = ∫ s in 0..w, 1 - s/w := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hw.le] at ht
    simp [tentSide,hw,max_eq_right (show 0 ≤ 1-t/w by
      have := (div_le_iff₀ hw).mpr (by simpa using ht.2 : t ≤ (1 : ℝ)*w)
      linarith)]
  rw [hzero,hline,intervalIntegral.integral_sub ((by fun_prop : Continuous (fun _ : ℝ => (1:ℝ))).intervalIntegrable 0 w)
    ((by fun_prop : Continuous (fun s : ℝ => s/w)).intervalIntegrable 0 w)]
  simp [intervalIntegral.integral_div, integral_id]
  field_simp
  ring

lemma side_baseline {q : ℝ → ℝ} {w D : ℝ} (hq : Continuous q)
    (hw : 0 ≤ w) (hD : w ≤ D) (hfit : ∀ s ∈ Set.Icc 0 D, tentSide w s ≤ q s) :
    w/2 ≤ ∫ s in 0..D, q s := by
  rw [← tentSide_integral hw hD]
  exact intervalIntegral.integral_mono_on (hw.trans hD)
    ((tentSide_continuous w).intervalIntegrable ..) (hq.intervalIntegrable ..) hfit

lemma side_with_excess {q : ℝ → ℝ} {w D δ : ℝ} (hq : Continuous q)
    (hw : 0 ≤ w) (hD : w ≤ D) (hfit : ∀ s ∈ Set.Icc 0 D, tentSide w s ≤ q s)
    (hδ : 0 ≤ δ) (hδD : δ ≤ D) (hex : δ^2/8 ≤ ∫ s in 0..δ, q s - tentSide w s) :
    w/2 + δ^2/8 ≤ ∫ s in 0..D, q s := by
  have hc := hq.sub (tentSide_continuous w)
  have hpos := intervalIntegral.integral_nonneg (μ := volume) (f := fun s => q s - tentSide w s)
    hδD (fun s hs => sub_nonneg.mpr (hfit s ⟨hδ.trans hs.1, hs.2⟩))
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (hc.intervalIntegrable 0 δ) (hc.intervalIntegrable δ D)
  simp only [Pi.sub_apply] at hsum
  rw [intervalIntegral.integral_sub (hq.intervalIntegrable 0 D) ((tentSide_continuous w).intervalIntegrable 0 D),
    tentSide_integral hw hD] at hsum
  linarith



lemma side_with_curvature_excess (p : ℝ[X]) {a M δ w D σ : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1)
    (hap : 1 ≤ p.eval a) (hw : 0 ≤ w) (hw2 : w ≤ 2) (hwD : w ≤ D)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hM : 0 ≤ M) (hsmall : M * δ ≤ 1/4)
    (hsign : σ = 1 ∨ σ = -1) (hslope : 0 ≤ σ * p.derivative.eval a)
    (hcurv : ∀ t ∈ Set.Icc (-2 : ℝ) 2, -(2*M) ≤ p.derivative.derivative.eval t)
    (hroot : p.eval (a + σ*D) = 0)
    (hfit : ∀ s ∈ Set.Icc 0 D, tentSide w s ≤ p.eval (a+σ*s)) :
    w/2 + δ^2/8 ≤ ∫ s in 0..D, p.eval (a+σ*s) := by
  have hD : 0 < D := by
    rcases (hw.trans hwD).eq_or_lt with hz | h
    · rw [← hz] at hroot
      simp at hroot
      linarith
    · exact h
  have hlength : δ ≤ D := by
    by_contra! h
    have hgap := shoulder_excess p ha hap hw2 hδ hδ' hM hsmall hsign hslope hcurv D ⟨hD.le,h.le⟩
    have hnn : 0 ≤ tentSide w D := by unfold tentSide; split <;> simp
    linarith
  exact side_with_excess (by fun_prop) hw hwD hfit hδ hlength
    (shoulder_excess_integral p ha hap hw2 hδ hδ' hM hsmall hsign hslope hcurv)

/-- A triangle of normalized base and height has area one. The curvature bound forces
strictly more area under the polynomial between the two bounding roots. -/
theorem lobe_area_gap (p : ℝ[X]) {a L U M δ : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1)
    (hL : L ≤ -1) (hU : 1 ≤ U) (hlroot : p.eval L = 0) (huroot : p.eval U = 0)
    (hap : 1 ≤ p.eval a)
    (hleft : ∀ s ∈ Set.Icc 0 (a-L), tentSide (a+1) s ≤ p.eval (a-s))
    (hright : ∀ s ∈ Set.Icc 0 (U-a), tentSide (1-a) s ≤ p.eval (a+s))
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hM : 0 ≤ M) (hsmall : M * δ ≤ 1/4)
    (hcurv : ∀ t ∈ Set.Icc (-2 : ℝ) 2, -(2*M) ≤ p.derivative.derivative.eval t) :
    1 + δ^2/8 ≤ ∫ x in L..U, p.eval x := by
  have lw : 0 ≤ a+1 := by linarith [ha.1]
  have rw' : 0 ≤ 1-a := by linarith [ha.2]
  have lD : a+1 ≤ a-L := by linarith
  have rD : 1-a ≤ U-a := by linarith
  have left_area : (∫ s in 0..a-L, p.eval (a-s)) = ∫ x in L..a, p.eval x := by
    rw [intervalIntegral.integral_comp_sub_left (fun t => p.eval t) a]
    simp
  have right_area : (∫ s in 0..U-a, p.eval (a+s)) = ∫ x in a..U, p.eval x := by
    rw [intervalIntegral.integral_comp_add_left (fun t => p.eval t) a]
    simp
  have hall := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (p.continuous.intervalIntegrable L a) (p.continuous.intervalIntegrable a U)
  have htotal : (∫ s in 0..a-L, p.eval (a-s)) + (∫ s in 0..U-a, p.eval (a+s)) =
      ∫ x in L..U, p.eval x := left_area ▸ right_area ▸ hall
  by_cases hder : 0 ≤ p.derivative.eval a
  · have hb := side_baseline (by fun_prop) lw lD hleft
    have hx := side_with_curvature_excess p (σ := 1) ha hap rw' (by linarith [ha.1]) rD
      hδ hδ' hM hsmall (Or.inl rfl) (by simpa) hcurv (by simpa using huroot) (by simpa using hright)
    simp only [one_mul] at hx
    linarith
  · have hb := side_baseline (by fun_prop) rw' rD hright
    have hx := side_with_curvature_excess p (σ := -1) ha hap lw (by linarith [ha.2]) lD
      hδ hδ' hM hsmall (Or.inr rfl) (by simp; linarith) hcurv
      (by simpa [sub_eq_add_neg] using hlroot) (by simpa [sub_eq_add_neg] using hleft)
    simp only [neg_one_mul, ← sub_eq_add_neg] at hx
    linarith



lemma tentSide_lower {k w s : ℝ} (hw : 0 < w) (hw2 : w ≤ 2)
    (hk : 0 ≤ k) (hfit : k ≤ w-s) : k/2 ≤ tentSide w s := by
  rw [tentSide, if_pos hw]
  apply le_trans _ (le_max_right _ _)
  rw [show 1-s/w = (w-s)/w by field_simp]
  apply (le_div_iff₀ hw).mpr
  nlinarith [mul_le_mul_of_nonneg_left hw2 hk]

lemma triangle_lower (p : ℝ[X]) {a L U : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1)
    (hL : L ≤ -1) (hU : 1 ≤ U) (hap : 1 ≤ p.eval a)
    (hleft : ∀ s ∈ Set.Icc 0 (a-L), tentSide (a+1) s ≤ p.eval (a-s))
    (hright : ∀ s ∈ Set.Icc 0 (U-a), tentSide (1-a) s ≤ p.eval (a+s)) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, (1-|x|)/2 ≤ p.eval x := by
  intro x hx
  have hk : 0 ≤ 1-|x| := by
    linarith [abs_le.mpr hx]
  obtain h | h | h := lt_trichotomy x a
  · have ht := hleft (a-x) ⟨by linarith, by linarith [hx.1]⟩
    rw [sub_sub_cancel] at ht
    apply le_trans _ ht
    apply tentSide_lower (by linarith [hx.1]) (by linarith [ha.2]) hk
    linarith [neg_abs_le x]
  · subst x
    linarith [abs_nonneg a]
  · have ht := hright (x-a) ⟨by linarith, by linarith [hx.2]⟩
    rw [add_sub_cancel] at ht
    apply le_trans _ ht
    apply tentSide_lower (by linarith [hx.2]) (by linarith [ha.1]) hk
    linarith [le_abs_self x]

end RealRootedTriangle

open Finset
open scoped BigOperators
namespace TriangleGrowth

noncomputable def R {n : ℕ} (c : ℝ) (b : Fin n → ℝ) (x : ℝ) := c * ∏ i, (1 + b i * x)
noncomputable def Z {n : ℕ} (c : ℝ) (b : Fin n → ℝ) (z : ℂ) := (c : ℂ) * ∏ i, (1 + (b i : ℂ) * z)

theorem factor_bound (w : ℂ) : ‖1 + w‖ ≤ Real.exp (w.re + ‖w‖^2/2) := by
  have he := Real.add_one_le_exp (2*w.re + ‖w‖^2)
  have hn : ‖1+w‖^2 = 1+2*w.re+‖w‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
      Complex.one_im, Complex.add_im, zero_add]
    ring
  have hs : (Real.exp (w.re+‖w‖^2/2))^2 = Real.exp (2*w.re+‖w‖^2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  nlinarith [Real.exp_pos (w.re+‖w‖^2/2)]

theorem growth {n : ℕ} (c : ℝ) (hc : 0 ≤ c) (b : Fin n → ℝ) (z : ℂ) :
    ‖Z c b z‖ ≤ c * Real.exp (z.re * (∑ i, b i) + (‖z‖^2/2) * ∑ i, (b i)^2) := by
  rw [Z,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,norm_prod]
  apply mul_le_mul_of_nonneg_left _ hc
  calc
    _ ≤ ∏ i, Real.exp (((b i : ℂ)*z).re + ‖(b i : ℂ)*z‖^2/2) :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => factor_bound _)
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
        norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,Finset.sum_add_distrib,
        Finset.mul_sum]
      apply congrArg₂ (· + ·)
      · exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
      · simp only [div_eq_mul_inv]
        apply Finset.sum_congr rfl
        intro i _
        ring

theorem half_lower {n : ℕ} (b : Fin n → ℝ) {c x : ℝ} (_hc : 0 ≤ c)
    (hb : ∀ i, |b i| ≤ 1) (hx : |x| ≤ 1/4) :
    c * R c b (2*x) ≤ (R c b x)^2 := by
  have hbx (i : Fin n) : |b i * x| ≤ 1/4 := by
    rw [abs_mul]; exact (mul_le_mul (hb i) hx (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hprod := Finset.prod_le_prod (s := Finset.univ)
    (f := fun i : Fin n => 1 + b i*(2*x)) (g := fun i => (1+b i*x)^2)
    (fun i _ => by have := (abs_le.mp (hbx i)).1; linarith)
    (fun i _ => by nlinarith [sq_nonneg (b i*x)])
  unfold R
  rw [mul_pow, ← Finset.prod_pow] 
  nlinarith [mul_le_mul_of_nonneg_left hprod (sq_nonneg c)]

theorem height_bound {n : ℕ} (b : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ i, |b i| ≤ 1) (ht : ∀ x : ℝ, |x| ≤ 1/2 → 1/4 ≤ R c b x)
    (hint : (∫ x in (-(1/4):ℝ)..1/4, R c b x) ≤ 2) : c ≤ 64 := by
  by_contra! h
  have hlow (x : ℝ) (hx : x ∈ Set.Icc (-(1/4):ℝ) (1/4)) : 4 < R c b x := by
    have hxa : |x| ≤ 1/4 := abs_le.mpr hx
    have h' := half_lower b hc hb hxa
    have hx' : |2*x| ≤ 1/2 := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
    have hp := mul_le_mul_of_nonneg_left (ht _ hx') hc
    have hz := ht x (by linarith)
    nlinarith
  have hcont : Continuous (R c b) := by unfold R; fun_prop
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (show (-(1/4):ℝ)<1/4 by norm_num) (f := fun _ : ℝ => (4:ℝ)) (g := R c b)
    continuousOn_const hcont.continuousOn (fun x hx => (hlow x ⟨hx.1.le,hx.2⟩).le)
    ⟨0, by norm_num, hlow 0 (by norm_num)⟩
  norm_num at hlt
  linarith

private theorem real_prod_le {n : ℕ} (b : Fin n → ℝ) {x : ℝ} (hx : ∀ i, 0 ≤ 1+b i*x) :
    (∏ i, (1+b i*x)) ≤ Real.exp ((∑ i, b i)*x) := by
  rw [Finset.sum_mul, Real.exp_sum]
  exact Finset.prod_le_prod (fun i _ => hx i) (fun i _ => by simpa [add_comm] using Real.add_one_le_exp (b i*x))

theorem root_bounds {n : ℕ} (b : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) (h64 : c ≤ 64)
    (hb : ∀ i, |b i| ≤ 1)
    (hminus : 1/4 ≤ R c b (-(1/2))) (hplus : 1/4 ≤ R c b (1/2)) :
    |∑ i, b i| ≤ 16 ∧ (∑ i, (b i)^2) ≤ 64 := by
  let S := ∑ i, b i
  let B := ∑ i, (b i)^2
  have hm (i : Fin n) := abs_le.mp (hb i)
  have hreal (x : ℝ) (hx : |x| ≤ 1/2) : R c b x ≤ c * Real.exp (S*x) := by
    apply mul_le_mul_of_nonneg_left _ hc
    apply real_prod_le
    intro i
    have ha : |b i*x| ≤ 1/2 := by
      rw [abs_mul]; simpa using mul_le_mul (hb i) hx (abs_nonneg _) (by norm_num)
    linarith [(abs_le.mp ha).1]
  have two : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hexp (k : ℕ) : (2:ℝ)^k ≤ Real.exp k := by
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) two k
    simpa [← Real.exp_nat_mul] using he
  have hs (x : ℝ) (hx : |x| ≤ 1/2) (hval : 1/4 ≤ R c b x) : -(S*x) ≤ 8 := by
    have h' := hval.trans (hreal x hx)
    have he := mul_le_mul_of_nonneg_right h' (Real.exp_pos (-(S*x))).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at he
    have he' : Real.exp (-(S*x)) ≤ 256 := by linarith
    exact Real.exp_le_exp.mp (he'.trans (by norm_num at *; exact_mod_cast hexp 8))
  have hsm := hs (-(1/2)) (by norm_num) hminus
  have hsp := hs (1/2) (by norm_num) hplus
  refine ⟨abs_le.mpr ⟨by change -16 ≤ S; linarith, by change S ≤ 16; linarith⟩, ?_⟩
  have he (i : Fin n) : (1+b i*(-(1/2))) * (1+b i*(1/2)) = 1-(b i)^2/4 := by ring
  have hp : R c b (-(1/2)) * R c b (1/2) = c^2 * ∏ i, (1-(b i)^2/4) := by
    unfold R
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]; simp only [he]; ring
  have hprod : (∏ i, (1-(b i)^2/4)) ≤ Real.exp (-B/4) := by
    change _ ≤ Real.exp (-(∑ i, (b i)^2)/4)
    rw [← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro i _
      nlinarith [(hm i).1,(hm i).2, mul_nonneg (sub_nonneg.mpr (hm i).2) (show 0 ≤ 1+b i by linarith [(hm i).1])]
    · intro i _
      linarith [Real.add_one_le_exp (-(b i)^2/4)]
  have hh := mul_le_mul hminus hplus (by norm_num) (by linarith)
  rw [hp] at hh
  have hm' := hh.trans (mul_le_mul_of_nonneg_left hprod (sq_nonneg c))
  have ha := mul_le_mul_of_nonneg_right hm' (Real.exp_pos (B/4)).le
  rw [mul_assoc (c^2), ← Real.exp_add, show -B/4+B/4=0 by ring, Real.exp_zero, mul_one] at ha
  have hbnd : Real.exp (B/4) ≤ 65536 := by nlinarith [mul_nonneg (sub_nonneg.mpr h64) (show 0≤64+c by linarith)]
  have hh16 := hexp 16
  norm_num at hh16
  change B ≤ 64
  linarith [Real.exp_le_exp.mp (hbnd.trans hh16)]

noncomputable def complexBound := 64 * Real.exp 336

theorem disc_bound {n : ℕ} (b : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) (h64 : c ≤ 64)
    (hb : ∀ i, |b i| ≤ 1) (hm : 1/4 ≤ R c b (-(1/2))) (hp : 1/4 ≤ R c b (1/2))
    (z : ℂ) (hz : ‖z‖ ≤ 3) : ‖Z c b z‖ ≤ complexBound := by
  obtain ⟨hs,hb'⟩ := root_bounds b hc h64 hb hm hp
  apply (growth c hc b z).trans
  apply mul_le_mul h64 _ (Real.exp_pos _).le (by norm_num)
  apply Real.exp_le_exp.mpr
  have hs' : z.re*(∑ i, b i) ≤ 3*16 := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul (z.abs_re_le_norm.trans hz) hs (abs_nonneg _) (by norm_num))
  have hn : ‖z‖^2 ≤ 9 := by nlinarith [sq_nonneg (‖z‖-3),mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 3+‖z‖ by positivity)]
  have hb'' := mul_le_mul (show ‖z‖^2/2 ≤ 9/2 by linarith) hb'
    (Finset.sum_nonneg (fun i _ => sq_nonneg (b i))) (by norm_num)
  linarith

end TriangleGrowth

open Set MeasureTheory Polynomial
open scoped Interval Polynomial

namespace RealRootedTriangle

/-- The triangle has base from -1 to 1 and apex (a,1). Its shoulders, including the
zero extension up to each root, are below the polynomial. -/
structure FitsLobe (p : ℝ[X]) (a L U : ℝ) : Prop where
  apex : a ∈ Set.Icc (-1 : ℝ) 1
  leftBound : L ≤ -1
  rightBound : 1 ≤ U
  leftRoot : p.eval L = 0
  rightRoot : p.eval U = 0
  height : 1 ≤ p.eval a
  leftSide : ∀ s ∈ Set.Icc 0 (a-L), tentSide (a+1) s ≤ p.eval (a-s)
  rightSide : ∀ s ∈ Set.Icc 0 (U-a), tentSide (1-a) s ≤ p.eval (a+s)

noncomputable def shoulderLength : ℝ := 1 / (4 * (TriangleGrowth.complexBound + 1))

lemma shoulderLength_pos : 0 < shoulderLength := by
  unfold shoulderLength TriangleGrowth.complexBound
  positivity

private lemma complexBound_nonneg : 0 ≤ TriangleGrowth.complexBound := by
  unfold TriangleGrowth.complexBound
  positivity

private lemma shoulderLength_le_one : shoulderLength ≤ 1 := by
  unfold shoulderLength
  apply (div_le_iff₀ (by linarith [complexBound_nonneg] : (0:ℝ)<4*(TriangleGrowth.complexBound+1))).mpr
  linarith [complexBound_nonneg]

private lemma shoulderLength_small : TriangleGrowth.complexBound * shoulderLength ≤ 1/4 := by
  rw [shoulderLength, ← mul_div_assoc]
  apply (div_le_iff₀ (by linarith [complexBound_nonneg] : (0:ℝ)<4*(TriangleGrowth.complexBound+1))).mpr
  linarith

lemma fitsLobe_nonneg (p : ℝ[X]) {a L U : ℝ} (h : FitsLobe p a L U) :
    ∀ x ∈ Set.Icc L U, 0 ≤ p.eval x := by
  intro x hx
  have tn (w s : ℝ) : 0 ≤ tentSide w s := by
    unfold tentSide
    split <;> simp
  by_cases hxa : x ≤ a
  · have ht := h.leftSide (a-x) ⟨sub_nonneg.mpr hxa, by linarith [hx.1]⟩
    rw [sub_sub_cancel] at ht
    exact (tn _ _).trans ht
  · have ht := h.rightSide (x-a) ⟨by linarith, by linarith [hx.2]⟩
    rw [add_sub_cancel] at ht
    exact (tn _ _).trans ht

theorem real_rooted_area_gap (p : ℝ[X]) (hs : p.Splits) {a L U : ℝ} (h : FitsLobe p a L U) :
    1 + shoulderLength^2 / 8 ≤ ∫ x in L..U, p.eval x := by
  by_cases harea : (∫ x in L..U, p.eval x) ≤ 2
  · have ht := triangle_lower p h.apex h.leftBound h.rightBound h.height h.leftSide h.rightSide
    have hpos (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < p.eval x := by
      have := ht x ⟨hx.1.le,hx.2.le⟩
      have h' : |x| < 1 := abs_lt.mpr hx
      linarith
    obtain ⟨n,b,hb,hfac⟩ := normalized_factorization p hs hpos
    have hc : 0 ≤ p.eval 0 := (hpos 0 (by norm_num)).le
    have hre (x : ℝ) : p.eval x = TriangleGrowth.R (p.eval 0) b x := by
      conv_lhs => rw [hfac]
      simp [TriangleGrowth.R, Polynomial.eval_prod]
    have hz (z : ℂ) : (p.map Complex.ofRealHom).eval z = TriangleGrowth.Z (p.eval 0) b z := by
      conv_lhs => rw [hfac]
      simp [TriangleGrowth.Z, Polynomial.map_prod, Polynomial.eval_prod]
    have ht' (x : ℝ) (hx : |x| ≤ 1/2) : 1/4 ≤ TriangleGrowth.R (p.eval 0) b x := by
      rw [← hre]
      have h1 : |x| ≤ 1 := by linarith
      linarith [ht x (abs_le.mp h1)]
    have hnn := fitsLobe_nonneg p h
    have hnnae : 0 ≤ᵐ[volume.restrict (Ioc L U)] fun x => p.eval x := by
      apply (ae_restrict_iff' measurableSet_Ioc).mpr
      exact Filter.Eventually.of_forall fun x hx => hnn x ⟨hx.1.le,hx.2⟩
    have hi := intervalIntegral.integral_mono_interval (μ := volume) (f := fun x => p.eval x)
      (show L ≤ -(1/4) by linarith [h.leftBound]) (show (- (1/4) : ℝ) ≤ 1/4 by norm_num)
      (show 1/4 ≤ U by linarith [h.rightBound]) hnnae (p.continuous.intervalIntegrable L U)
    have heq : (fun x => p.eval x) = TriangleGrowth.R (p.eval 0) b := funext hre
    have hi' := hi.trans harea
    change (∫ x in (-(1/4):ℝ)..1/4, (fun x => p.eval x) x) ≤ 2 at hi'
    rw [heq] at hi'
    have h64 := TriangleGrowth.height_bound b hc hb ht' hi'
    have hcomplex (z : ℂ) (hm : ‖z‖ ≤ 3) : ‖(p.map Complex.ofRealHom).eval z‖ ≤ TriangleGrowth.complexBound := by
      rw [hz]
      exact TriangleGrowth.disc_bound b hc h64 hb (ht' _ (by norm_num)) (ht' _ (by norm_num)) z hm
    exact lobe_area_gap p h.apex h.leftBound h.rightBound h.leftRoot h.rightRoot h.height
      h.leftSide h.rightSide shoulderLength_pos.le shoulderLength_le_one complexBound_nonneg
      shoulderLength_small (curvature_of_complex_bound p hcomplex)
  · have hδ := shoulderLength_le_one
    have hδ0 := shoulderLength_pos
    nlinarith [mul_nonneg (sub_nonneg.mpr hδ) (show 0 ≤ 1 + shoulderLength by linarith)]

noncomputable def ratioBound : ℝ := 1 / (1 + shoulderLength^2 / 8)

theorem ratioBound_lt_one : ratioBound < 1 := by
  unfold ratioBound
  have hsq : 0 < shoulderLength^2 := sq_pos_of_pos shoulderLength_pos
  exact (div_lt_one (by positivity)).mpr (by linarith)

theorem real_rooted_ratio_bound (p : ℝ[X]) (hs : p.Splits) {a L U : ℝ} (h : FitsLobe p a L U) :
    1 / (∫ x in L..U, p.eval x) ≤ ratioBound := by
  exact one_div_le_one_div_of_le (by positivity) (real_rooted_area_gap p hs h)


end RealRootedTriangle

theorem OMA.solution : OMA.R_mo_441947_R1.H1 := by
  refine ⟨RealRootedTriangle.ratioBound, RealRootedTriangle.ratioBound_lt_one, ?_⟩
  rintro r ⟨p, a, L, U, hs, ha, hL, hU, hl, hu, _, hap, hleft, hright, rfl⟩
  exact RealRootedTriangle.real_rooted_ratio_bound p hs ⟨ha, hL, hU, hl, hu, hap, hleft, hright⟩
