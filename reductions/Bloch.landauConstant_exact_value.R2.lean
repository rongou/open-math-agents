import FormalConjectures.Wikipedia.Bloch
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Rademacher's Landau constant conjecture via Gaussian-rational polynomials

The upper comparison is the known Rademacher bound and agrees with the first
hypothesis of the merged R1 reduction. The lower comparison requires only
explicit polynomials with coefficients in the Gaussian rationals.

Dilating the input by a radius below one lets us approximate uniformly on
the closed unit disk with normalized Gaussian-rational polynomials. The
image of the smaller original disk is compact inside the open full image.
That containment transfers every strict covering threshold to the
original holomorphic function.
-/

-- Credit: @pRizz

namespace OMA.R_Bloch_landauConstant_exact_value_R2

open Metric Set Filter Complex Polynomial
open scoped BigOperators NNReal ENNReal Pointwise Topology

theorem gaussian_dense (w : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℂ, (∃ x y : ℚ, v = (x : ℂ) + (y : ℂ) * Complex.I) ∧ ‖v - w‖ < ε := by
  have he : 0 < ε / 2 := half_pos hε
  obtain ⟨x,hxl,hxu⟩ : ∃ x : ℚ, w.re - ε/2 < (x : ℝ) ∧ (x : ℝ) < w.re + ε/2 :=
    exists_rat_btwn (by linarith)
  obtain ⟨y,hyl,hyu⟩ : ∃ y : ℚ, w.im - ε/2 < (y : ℝ) ∧ (y : ℝ) < w.im + ε/2 :=
    exists_rat_btwn (by linarith)
  let v : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  refine ⟨v,⟨x,y,rfl⟩,?_⟩
  have hx : |(x : ℝ)-w.re| < ε/2 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hy : |(y : ℝ)-w.im| < ε/2 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hsplit : v-w = (((x : ℝ)-w.re : ℝ) : ℂ) +
      (((y : ℝ)-w.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [v,Complex.mul_re,Complex.mul_im]
  rw [hsplit]
  calc
    _ ≤ ‖(((x : ℝ)-w.re : ℝ) : ℂ)‖ +
        ‖(((y : ℝ)-w.im : ℝ) : ℂ)*Complex.I‖ := norm_add_le _ _
    _ < ε := by
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs]
      linarith

private theorem one_gaussian : (∃ x y : ℚ, 1 = (x : ℂ) + (y : ℂ) * Complex.I) := ⟨1,0,by norm_num⟩

private theorem estimate_sum {n : ℕ} {a b : ℕ → ℂ} {z : ℂ}
    (hz : ‖z‖ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ j ∈ Finset.range n, ‖b j-a j‖ < ε/(n+1)) :
    ‖(∑ j ∈ Finset.range n, b j*z^j) - ∑ j ∈ Finset.range n, a j*z^j‖ < ε := by
  have he : 0 ≤ ε / ((n : ℝ)+1) := by positivity
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  apply (norm_sum_le _ _).trans_lt
  have hm : (∑ j ∈ Finset.range n, ‖(b j-a j)*z^j‖) ≤
      ∑ _j ∈ Finset.range n, ε / ((n : ℝ)+1) := by
    apply Finset.sum_le_sum
    intro j hj
    rw [norm_mul,norm_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hz) (norm_nonneg _)).trans
      (by rw [mul_one]; exact (h j hj).le)
  apply hm.trans_lt
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  nlinarith

set_option maxHeartbeats 1200000 in
theorem gaussian_polynomial_approximation {f : ℂ → ℂ} {R : ℝ≥0}
    (hR : (1 : ℝ≥0) < R) (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hder : deriv f 0 = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ[X], p.coeff 1 = 1 ∧ (∀ j, (∃ x y : ℚ, (p.coeff j) = (x : ℂ) + (y : ℂ) * Complex.I)) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ‖p.eval z - f z‖ < ε := by
  let F := cauchyPowerSeries f (0 : ℂ) R
  let a := F.coeff
  have hF : HasFPowerSeriesOnBall f F 0 R :=
    hf.hasFPowerSeriesOnBall (zero_lt_one.trans hR)
  have ha : a 1 = 1 := hF.hasFPowerSeriesAt.deriv.symm.trans hder
  obtain ⟨s,hs1,hsR⟩ := exists_between hR
  have hUniform := hF.tendstoUniformlyOn' (r' := s) (by exact_mod_cast hsR)
  have hh := Metric.tendstoUniformlyOn_iff.mp hUniform (ε / 2) (half_pos hε)
  have hN : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧
      ∀ z ∈ ball (0 : ℂ) s, dist (F.partialSum n (z-0)) (f z) < ε/2 :=
    (eventually_ge_atTop 2).and (hh.mono (fun _ hn z hz => by
      rw [dist_comm]
      exact hn z hz))
  obtain ⟨n,hn,hnear⟩ := hN.exists
  have hb0 (j : ℕ) : ∃ b : ℂ, (∃ x y : ℚ, b = (x : ℂ) + (y : ℂ) * Complex.I) ∧ ‖b-a j‖ < (ε/2)/(n+1) ∧
      (j=1 → b=1) := by
    by_cases hj : j=1
    · subst j
      exact ⟨1,one_gaussian,by rw [ha,sub_self,norm_zero]; positivity,fun _ => rfl⟩
    · obtain ⟨b,hb,hclose⟩ := gaussian_dense (a j) (by positivity : 0 < (ε/2)/(n+1))
      exact ⟨b,hb,hclose,fun h => (hj h).elim⟩
  choose b hb hclose hone using hb0
  let p : ℂ[X] := ∑ j ∈ Finset.range n, monomial j (b j)
  have hcoeff (j : ℕ) : p.coeff j = if j < n then b j else 0 := by
    simp [p,finsetSum_coeff,coeff_monomial,eq_comm]
  refine ⟨p,?_,?_,?_⟩
  · rw [hcoeff,if_pos (by omega)]
    exact hone 1 rfl
  · intro j
    rw [hcoeff]
    split
    · exact hb j
    · exact ⟨0,0,by norm_num⟩
  · intro z hz
    have hnorm : ‖z‖ ≤ 1 := by simpa [mem_closedBall,dist_zero_right] using hz
    have hz' : z ∈ ball (0 : ℂ) s := by
      simpa [mem_ball,dist_zero_right] using hnorm.trans_lt
        (show (1 : ℝ) < s by exact_mod_cast hs1)
    have hnear' : ‖(∑ j ∈ Finset.range n, a j*z^j)-f z‖ < ε/2 := by
      simpa [dist_eq_norm,FormalMultilinearSeries.partialSum,
        FormalMultilinearSeries.apply_eq_pow_smul_coeff,a,smul_eq_mul,mul_comm] using
          hnear z hz'
    have heval : p.eval z = ∑ j ∈ Finset.range n, b j*z^j := by
      simp [p,eval_finsetSum,eval_monomial]
    rw [heval]
    have hb' := estimate_sum hnorm (half_pos hε) (fun j _ => hclose j)
    have he : (∑ j ∈ Finset.range n, b j*z^j) - f z =
        ((∑ j ∈ Finset.range n, b j*z^j) - ∑ j ∈ Finset.range n, a j*z^j) +
        ((∑ j ∈ Finset.range n, a j*z^j) - f z) := by abel
    rw [he]
    exact (norm_add_le _ _).trans_lt (by linarith)

private theorem image_open {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hder : deriv f 0 = 1) : IsOpen (f '' (ball (0 : ℂ) 1)) := by
  have ho : IsOpen (ball (0 : ℂ) 1) := isOpen_ball
  have h0 : (0 : ℂ) ∈ (ball (0 : ℂ) 1) := mem_ball_self zero_lt_one
  rcases (hf.analyticOnNhd ho).is_constant_or_isOpen
      (convex_ball (0 : ℂ) (1 : ℝ)).isPreconnected with ⟨w,hw⟩ | hops
  · have he : f =ᶠ[𝓝 0] fun _ => w := by
      filter_upwards [ho.mem_nhds h0] using hw
    have h := ((hasDerivAt_const (x := (0 : ℂ)) w).congr_of_eventuallyEq he).deriv
    rw [hder] at h
    exact (one_ne_zero h).elim
  · exact hops (ball (0 : ℂ) 1) Subset.rfl ho

theorem scaled_polynomial_image {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hder : deriv f 0 = 1) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    ∃ p : ℂ[X], p.coeff 1 = 1 ∧ (∀ j, (∃ x y : ℚ, (p.coeff j) = (x : ℂ) + (y : ℂ) * Complex.I)) ∧
      ∀ z ∈ (ball (0 : ℂ) 1), (r : ℂ) * p.eval z ∈ f '' (ball (0 : ℂ) 1) := by
  let K := f '' closedBall (0 : ℂ) r
  have hsub : closedBall (0 : ℂ) r ⊆ (ball (0 : ℂ) 1) := closedBall_subset_ball hr₁
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn (hf.continuousOn.mono hsub)
  have hKU : K ⊆ f '' (ball (0 : ℂ) 1) := image_mono hsub
  obtain ⟨δ,hδ,hthick⟩ := hK.exists_thickening_subset_open (image_open hf hder) hKU
  let R : ℝ≥0 := ⟨(1 + r⁻¹)/2,by positivity⟩
  have hrinv : 1 < r⁻¹ := (one_lt_inv₀ hr).mpr hr₁
  have hR : (1 : ℝ≥0) < R := by
    change (1 : ℝ) < (1 + r⁻¹)/2
    linarith
  have hrr : r*(R : ℝ) < 1 := by
    change r*((1+r⁻¹)/2)<1
    rw [← mul_div_assoc, mul_add, mul_one, mul_inv_cancel₀ hr.ne']
    linarith
  let scale : ℂ → ℂ := fun z => (r : ℂ)*z
  let g : ℂ → ℂ := fun z => f (scale z) / (r : ℂ)
  have hmap : MapsTo scale (closedBall (0 : ℂ) R) (ball (0 : ℂ) 1) := by
    intro z hz
    have hn : ‖z‖ ≤ R := by simpa [mem_closedBall,dist_zero_right] using hz
    rw [mem_ball,dist_zero_right]
    simpa [scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] using
      (mul_le_mul_of_nonneg_left hn hr.le).trans_lt hrr
  have hscaled : DifferentiableOn ℂ scale (closedBall 0 R) := by
    dsimp [scale]
    fun_prop
  have hg : DifferentiableOn ℂ g (closedBall 0 R) :=
    (hf.comp hscaled hmap).div_const _
  have h0 : (0 : ℂ) ∈ (ball (0 : ℂ) 1) := mem_ball_self zero_lt_one
  have hstart : HasDerivAt f 1 (scale 0) := by
    have hd := (hf.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    simpa [scale,hder] using hd
  have hscale : HasDerivAt scale (r : ℂ) 0 := by
    simpa [scale] using (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hdg : deriv g 0 = 1 := by
    have hh := ((hstart.comp (0 : ℂ) hscale).div_const (r : ℂ)).deriv
    simpa [g,Function.comp_def,hrC] using hh
  obtain ⟨p,hp,hgauss,ha⟩ :=
    gaussian_polynomial_approximation hR hg hdg (div_pos hδ hr)
  refine ⟨p,hp,hgauss,?_⟩
  intro z hz
  have hnorm : ‖z‖ < 1 := by simpa [mem_ball,dist_zero_right] using hz
  have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall.mpr (by simpa using hnorm.le)
  have hzr : scale z ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall,dist_zero_right]
    simpa [scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] using
      mul_le_mul_of_nonneg_left hnorm.le hr.le
  have hval : (r : ℂ)*g z = f (scale z) := by
    change (r : ℂ)*(f (scale z)/(r : ℂ)) = f (scale z)
    field_simp
  apply hthick
  apply mem_thickening_iff.mpr
  refine ⟨f (scale z),⟨scale z,hzr,rfl⟩,?_⟩
  rw [dist_eq_norm,← hval,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  exact (mul_comm r _ ▸ (lt_div_iff₀ hr).mp (ha z hz'))

theorem covers_below_polyGood {B C : ℝ} (hB : ∀ p : ℂ[X], p.coeff 1 = 1 →
      (∀ j, (∃ x y : ℚ, (p.coeff j) = (x : ℂ) + (y : ℂ) * Complex.I)) → ∃ c : ℂ, ball c B ⊆ p.eval '' (ball (0 : ℂ) 1)) (hC : C < B)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hder : deriv f 0 = 1) : (∃ c : ℂ, ball c C ⊆ f '' (ball (0 : ℂ) 1)) := by
  by_cases hc : C ≤ 0
  · exact ⟨0,by simp [ball_eq_empty.mpr hc]⟩
  · have hb : 0 < B := (lt_of_not_ge hc).trans hC
    have hrat : C/B < 1 := (div_lt_one hb).mpr hC
    obtain ⟨r,hr0,hr1⟩ := exists_between (max_lt_iff.mpr ⟨zero_lt_one,hrat⟩)
    have hr : 0 < r := (le_max_left _ _).trans_lt hr0
    have hcr : C < r*B := (div_lt_iff₀ hb).mp ((le_max_right _ _).trans_lt hr0)
    obtain ⟨p,hp,ha,hs⟩ := scaled_polynomial_image hf hder hr hr1
    obtain ⟨c,hc⟩ := hB p hp ha
    let ρ : ℂ := r
    have hρ : ρ ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    have hk : ρ • ball c B = ball (ρ*c) (r*B) := by
      rw [_root_.smul_ball hρ,smul_eq_mul]
      simp [ρ,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    refine ⟨ρ*c,?_⟩
    intro w hw
    have hwb := ball_subset_ball hcr.le hw
    rw [← hk] at hwb
    obtain ⟨u,hu,rfl⟩ := Set.mem_smul_set.mp hwb
    obtain ⟨z,hz,rfl⟩ := hc hu
    exact hs z hz


/-- Rademacher's known upper comparison. -/
def H1 : Prop :=
  Bloch.landauConstant ≤ Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6)

/-- Every strict threshold is covered by each normalized Gaussian-rational polynomial. -/
def H2 : Prop :=
  ∀ B : ℝ, B < Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6) →
    ∀ p : ℂ[X], p.coeff 1 = 1 →
      (∀ j, ∃ x y : ℚ, p.coeff j = (x : ℂ) + (y : ℂ)*Complex.I) →
      ∃ c : ℂ, ball c B ⊆ p.eval '' ball (0 : ℂ) 1

theorem main : H1 → H2 → type_of% @Bloch.landauConstant_exact_value := by
  intro hUpper hPoly
  refine le_antisymm hUpper ?_
  apply le_of_forall_lt
  intro B hB
  obtain ⟨C,hBC,hC⟩ := exists_between hB
  obtain ⟨E,hBE,hEC⟩ := exists_between hBC
  let T : Set ℝ := {r | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
    deriv f 0 = 1 → ∃ c, ball c r ⊆ f '' ball (0 : ℂ) 1}
  have hTb : BddAbove T := by
    refine ⟨1,?_⟩
    intro r hr
    by_cases hpos : 0 < r
    · obtain ⟨c,hc⟩ := hr id differentiableOn_id (by simp)
      simp only [image_id] at hc
      exact Bloch.radius_le_of_ball_subset_ball (𝕜 := ℂ) hpos hc
    · linarith
  have hE : E ∈ T := fun f hf hd =>
    covers_below_polyGood (hPoly C hC) hEC hf hd
  exact hBE.trans_le (le_csSup hTb hE)

end OMA.R_Bloch_landauConstant_exact_value_R2
