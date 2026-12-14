import OMAReductions.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1
import Mathlib
-- uses note #477950

/-! # Davies's higher-dimensional rotation approximation

This proof combines the rotation smoothing argument of PR 117056 with the
bounded-frequency cubature and the scalar four-square minor-arc theorem.
The Farey dissection, Poisson transform of the four Gaussian theta factors,
and incomplete Kloosterman estimates supply the scalar estimate.
The component comments retain the mathematical sources and contributor credits.
-/

section

-- uses note #477950

/-! # Davies's rotation lower bound from the scalar four-square minor-arc estimate

Yu Masumoto (masmt555) proved the sphere projection, rational Haar cubature and
angular design results used below in lefttosolve2/open-math-agents PR 115319,
revision 123aebd81244864c00781c08a899512abe68793f. The quaternionic rotation
argument is adapted from that proof. The original four-square enumeration
comes from Yordan's formalization referenced in PR 12538, and the sphere
moment computation draws on Masumoto's PR 113334.

The additional argument samples rational rotations uniformly on a frequency
ball times the unit sphere. It clears their denominators and smooths a single
integer shell. A separation estimate on rational grids then extends control
from the fixed ball to any requested band.
-/

/- Four-dimensional lattice Fourier estimates and spherical rotation design

Davies, arXiv:2610.12301, Lemmas 4.2 to 4.4 and 6.2. The shell uses all integer
quaternions of norm p squared with equal weights. Its finite enumeration and
membership predicate follow Yordan's four-square formalization as reused in the
Erdős 338 squares proof, PR 12538. The one-dimensional weighted-moment recurrence,
positive mass, and termwise integration of the cosine series in the spherical marginal
reuse the checked proof in masmt555's Davies PR 113334. Rational cubature uses
Mathlib's strong law of large numbers and Cartan–Dieudonné theorem. -/

section
open MeasureTheory Finset Polynomial
open scoped InnerProductSpace

namespace Davies704ShellR2.SphereMoment

private theorem choose_second (k : ℕ) :
    ((2*(k+1)).choose 2 : ℝ) = (k+1:ℝ)*(2*k+1) := by
  have h : (2*(k+1)).choose 2 = (k+1)*(2*k+1) := by
    rw [Nat.choose_two_right, show 2*(k+1)-1=2*k+1 by omega]
    have h' : 2*(k+1)*(2*k+1) = (k+1)*(2*k+1)*2 := by ring
    rw [h',Nat.mul_div_cancel]
    decide
  exact_mod_cast h

private theorem mixed_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a b : Ω → ℝ) (k : ℕ)
    (hi : ∀ u v : ℕ, Integrable (fun x ↦ b x^u*a x^v) μ)
    (rad : ∀ t : ℝ, (∫ x, (a x+t*b x)^(2*(k+1)) ∂μ) =
      (1+t^2)^(k+1) * ∫ x, a x^(2*(k+1)) ∂μ) :
    (2*k+1:ℝ) * (∫ x, a x^(2*k)*b x^2 ∂μ) = ∫ x, a x^(2*(k+1)) ∂μ := by
  let m := 2*(k+1)
  let A := ∫ x, a x^m ∂μ
  let I (i : ℕ) := ∫ x, b x^i*a x^(m-i) ∂μ
  let P : ℝ[X] := ∑ i ∈ range (m+1), C ((m.choose i:ℝ)*I i)*X^i
  let Q : ℝ[X] := ∑ i ∈ range (k+2), C (((k+1).choose i:ℝ)*A)*X^(2*i)
  have heval (t : ℝ) : P.eval t = ∫ x, (a x+t*b x)^m ∂μ := by
    have hfun : (fun x ↦ (a x+t*b x)^m) = fun x ↦ ∑ i ∈ range (m+1),
          (((m.choose i:ℝ)*t^i)*(b x^i*a x^(m-i))) := by
      funext x
      rw [add_comm (a x), add_pow]
      apply sum_congr rfl
      intro i _
      rw [mul_pow]
      ring
    rw [hfun, integral_finsetSum _ (fun i _ ↦ (hi i _).const_mul _)]
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, integral_const_mul]
    apply sum_congr rfl
    intro i _
    dsimp [I]
    ring
  have hq (t : ℝ) : Q.eval t = (1+t^2)^(k+1)*A := by
    rw [add_comm 1, add_pow, sum_mul]
    simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    apply sum_congr rfl
    intro i _
    rw [pow_mul]
    ring
  have he : P = Q := Polynomial.funext fun t ↦ (heval t).trans ((rad t).trans (hq t).symm)
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 2) he
  simp only [P,Q,finsetSum_coeff,coeff_C_mul,coeff_X_pow, mul_ite, mul_one, mul_zero] at hc
  have hp2 : (∑ i ∈ range (m+1), if 2=i then (m.choose i:ℝ)*I i else 0) =
      (m.choose 2:ℝ)*I 2 := by simp [m]
  have hq2 : (∑ i ∈ range (k+2), if 2=2*i then ((k+1).choose i:ℝ)*A else 0) =
      (k+1:ℝ)*A := by
    simp only [show ∀ i : ℕ, (2=2*i) ↔ i=1 by intro i; omega]
    simp
  rw [hp2,hq2] at hc
  dsimp [m,I,A] at hc ⊢
  rw [choose_second, show 2*(k+1)-2 = 2*k by omega] at hc
  rw [show (fun x ↦ b x^2*a x^(2*k)) = fun x ↦ a x^(2*k)*b x^2 by funext x; ring] at hc
  nlinarith [show 0 < (k:ℝ)+1 by positivity]

theorem sphere_moment_recurrence {d : ℕ} (j : Fin d)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (hsphere : ∀ᵐ x ∂μ, ‖x‖ = 1)
    (hinv : ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      MeasurePreserving e μ μ) (k : ℕ) :
    ((d:ℝ)+2*k) * (∫ x, (x j)^(2*(k+1)) ∂μ) =
      (2*k+1:ℝ) * ∫ x, (x j)^(2*k) ∂μ := by
  let M := ∫ x, (x j)^(2*(k+1)) ∂μ
  let L (i : Fin d) := ∫ x, (x j)^(2*k)*(x i)^2 ∂μ
  have unit_coord {x : (EuclideanSpace ℝ (Fin d))} (hx : ‖x‖=1) (i : Fin d) : |x i| ≤ 1 := by
    simpa [Real.norm_eq_abs,hx] using PiLp.norm_apply_le x i
  have integrable_coords (i i' : Fin d) (u v : ℕ) :
      Integrable (fun x : (EuclideanSpace ℝ (Fin d)) ↦ (x i)^u*(x i')^v) μ := by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' (by fun_prop)
    filter_upwards [hsphere] with x hx
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_pow]
    exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (unit_coord hx _))
      (by positivity) (pow_le_one₀ (abs_nonneg _) (unit_coord hx _))
  have hL (i : Fin d) (hij : i ≠ j) : (2*k+1:ℝ)*L i = M := by
    apply mixed_moment μ (fun x : (EuclideanSpace ℝ (Fin d)) ↦ x j) (fun x : (EuclideanSpace ℝ (Fin d)) ↦ x i) k (integrable_coords i j)
    intro t
    let v : (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.single j 1 + t • EuclideanSpace.single i 1
    let w : (EuclideanSpace ℝ (Fin d)) := ‖v‖ • EuclideanSpace.single j 1
    have he : ‖v‖ = ‖w‖ := by simp [w,norm_smul,EuclideanSpace.single, PiLp.norm_single]
    let g := (ℝ ∙ (v-w))ᗮ.reflection
    have hg : g v = w := Submodule.reflection_sub he
    have hv (x : (EuclideanSpace ℝ (Fin d))) : inner ℝ v x = x j+t*x i := by
      simp [v, inner_add_left,real_inner_smul_left,EuclideanSpace.inner_single_left]
    have hw (x : (EuclideanSpace ℝ (Fin d))) : inner ℝ w x = ‖v‖*x j := by
      simp [w,real_inner_smul_left,EuclideanSpace.inner_single_left]
    have hnorm : ‖v‖^2 = 1+t^2 := by
      rw [← real_inner_self_eq_norm_sq, hv]
      simp [v,EuclideanSpace.single,PiLp.add_apply, PiLp.smul_apply,hij,hij.symm]
      ring
    have hmap := (hinv g).integral_comp g.toHomeomorph.measurableEmbedding
      (fun x : (EuclideanSpace ℝ (Fin d)) ↦ (inner ℝ w x)^(2*(k+1)))
    simp only [← hg,g.inner_map_map] at hmap
    calc (∫ x, (x j+t*x i)^(2*(k+1)) ∂μ) =
          ∫ x, (inner ℝ v x)^(2*(k+1)) ∂μ := by simp_rw [hv]
         _ = ∫ x, (inner ℝ w x)^(2*(k+1)) ∂μ := by simpa only [hg] using hmap
         _ = (1+t^2)^(k+1) * ∫ x, (x j)^(2*(k+1)) ∂μ := by
           simp_rw [hw, mul_pow]
           rw [integral_const_mul, pow_mul ‖v‖, hnorm]
  have hself : L j = M := by
    dsimp [L,M]
    simp_rw [← pow_add, show 2*k+2=2*(k+1) by omega]
  have hsum : ∑ i, L i = ∫ x, (x j)^(2*k) ∂μ := by
    dsimp [L]
    rw [← integral_finsetSum _ (fun i _ ↦ integrable_coords j i (2*k) 2)]
    apply integral_congr_ae
    filter_upwards [hsphere] with x hx
    rw [← mul_sum, ← EuclideanSpace.real_norm_sq_eq, hx]
    ring
  have hsum' : (∑ i ∈ (univ.erase j), (2*k+1:ℝ)*L i) = (d-1:ℕ)*M := by
    calc _ = ∑ _i ∈ (univ.erase j), M := by
            apply sum_congr rfl
            exact fun i hi ↦ hL i (mem_erase.mp hi).1
         _ = _ := by simp
  have heq := sum_erase_add univ (fun i ↦ (2*k+1:ℝ)*L i) (mem_univ j)
  rw [hsum',hself,← mul_sum,hsum] at heq
  have hd : 1 ≤ d := by have := j.isLt; omega
  rw [Nat.cast_sub hd, Nat.cast_one] at heq
  change ((d:ℝ)+2*k)*M = _
  linarith

theorem sphere_moment_of_recurrence {d : ℕ} (j : Fin d)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hsphere : ∀ᵐ x ∂μ, ‖x‖ = 1)
    (hinv : ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      MeasurePreserving e μ μ) (W : ℕ → ℝ)
    (hW : ∀ k : ℕ, ((d:ℝ)+2*k) * W (k+1) = (2*k+1:ℝ)*W k) (k : ℕ) :
    (∫ x, (x j)^(2*k) ∂μ)*W 0 = W k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := sphere_moment_recurrence j μ hsphere hinv k
    have hdn : 0 < d := by have := j.isLt; omega
    have hd : (d:ℝ)+2*k ≠ 0 := by positivity
    apply mul_left_cancel₀ hd
    calc ((d:ℝ)+2*k) * ((∫ x, (x j)^(2*(k+1)) ∂μ)*W 0) =
          (2*k+1) * ((∫ x, (x j)^(2*k) ∂μ)*W 0) := by
            rw [← mul_assoc, h, mul_assoc]
         _ = ((d:ℝ)+2*k)*W (k+1) := by rw [ih,hW]

end Davies704ShellR2.SphereMoment

open MeasureTheory Set Finset Filter
open scoped InnerProductSpace
namespace Davies704ShellR2.SphereMoment

private theorem coordinate_cos_series {d : ℕ} (j : Fin d)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (hsphere : ∀ᵐ x ∂μ, ‖x‖=1) (t : ℝ) :
    HasSum (fun n : ℕ ↦ ((-1:ℝ)^n*t^(2*n)/(2*n).factorial) * ∫ x, (x j)^(2*n) ∂μ)
      (∫ x, Real.cos (t*x j) ∂μ) := by
  let F (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) := (-1:ℝ)^n*(t*x j)^(2*n)/(2*n).factorial
  let B (n : ℕ) := |t|^(2*n)/(2*n).factorial
  have hB : HasSum B (Real.cosh |t|) := Real.hasSum_cosh |t|
  have hsum : HasSum (fun n ↦ ∫ x, F n x ∂μ) (∫ x, Real.cos (t*x j) ∂μ) := by
    apply MeasureTheory.hasSum_integral_of_dominated_convergence (fun n _ ↦ B n)
    · intro n
      dsimp [F]
      fun_prop
    · intro n
      filter_upwards [hsphere] with x hx
      have hcoord : |x j| ≤ 1 := by simpa [Real.norm_eq_abs,hx] using PiLp.norm_apply_le x j
      simp only [F,B,Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
        abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
      gcongr
      exact mul_le_of_le_one_right (abs_nonneg _) hcoord
    · exact Eventually.of_forall (fun _ ↦ hB.summable)
    · simp only [hB.tsum_eq]
      exact integrable_const _
    · exact Eventually.of_forall (fun x ↦ Real.hasSum_cos (t*x j))
  convert hsum using 1
  funext n
  dsimp only [F]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_pow]
  ring

set_option maxHeartbeats 1500000 in
theorem sphere_cosine_marginal {d : ℕ} (j : Fin d) (hd : 3 ≤ d)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hsphere : ∀ᵐ x ∂μ, ‖x‖=1)
    (hinv : ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      MeasurePreserving e μ μ) (t : ℝ) :
    (∫ x, Real.cos (t*x j) ∂μ) =
      (∫ u in (-1:ℝ)..1, Real.cos (t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
      (∫ u in (-1:ℝ)..1, (1-u^2)^(((d:ℝ)-3)/2)) := by
  let moment (a : ℝ) (n : ℕ) : ℝ :=
    ∫ u in (-1:ℝ)..1, u^(2*n) * (1-u^2)^a

  have moment_recurrence (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
      (2*n+2*a+3) * moment a (n+1) = (2*n+1) * moment a n := by
    let w (u : ℝ) := (1-u^2)^a
    have wc : Continuous w :=
      (Real.continuous_rpow_const ha).comp (by fun_prop : Continuous (fun u : ℝ => 1-u^2))
    let f (u : ℝ) := u^(2*n+1)*(1-u^2)^(a+1)
    let df (u : ℝ) := (2*(n:ℝ)+1)*(u^(2*n)*w u) -
      (2*(n:ℝ)+2*a+3)*(u^(2*(n+1))*w u)
    have fc : Continuous f := by
      exact (continuous_id.pow _).mul ((Real.continuous_rpow_const (by linarith : 0 ≤ a+1)).comp
        (by fun_prop : Continuous (fun u : ℝ => 1-u^2)))
    have deriv (u : ℝ) (hu : u ∈ Ioo (-1:ℝ) 1) : HasDerivAt f (df u) u := by
      have hu' : 0 < 1-u^2 := by nlinarith [hu.1,hu.2,mul_pos (sub_pos.mpr hu.2) (show 0 < u+1 by linarith [hu.1])]
      have hbase := (hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_pow 2 u)
      have hpow := (Real.hasDerivAt_rpow_const (Or.inl hu'.ne') (p:=a+1)).comp u hbase
      convert (hasDerivAt_pow (2*n+1) u).mul hpow using 1
      all_goals try rfl
      simp only [df,w,Function.comp_apply,Pi.sub_apply]
      rw [show a+1-1=a by ring, Real.rpow_add_one hu'.ne']
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
        pow_add,pow_one,Nat.reduceSub, zero_sub,Nat.mul_add,Nat.mul_one]
      ring
    have dc : Continuous df := by dsimp [df]; fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1:ℝ) ≤ 1)
      fc.continuousOn deriv (dc.intervalIntegrable _ _)
    have zero : f 1 - f (-1) = 0 := by
      have hp : a+1 ≠ 0 := by linarith
      simp [f,Real.zero_rpow hp]
    rw [zero] at h
    dsimp only [df] at h
    rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at h
    · exact (sub_eq_zero.mp h).symm
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

  have mass_positive (a : ℝ) (ha : 0 ≤ a) : 0 < moment a 0 := by
    simp only [moment,mul_zero,pow_zero,one_mul]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact ((Real.continuous_rpow_const ha).comp
        (by fun_prop : Continuous (fun u : ℝ => 1-u^2))).intervalIntegrable _ _
    · intro u hu
      apply Real.rpow_pos_of_pos
      nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0 < u+1 by linarith [hu.1])]
    · norm_num

  have cosine_moments (a x : ℝ) (ha : 0 ≤ a) :
      HasSum (fun n : ℕ => ((-1:ℝ)^n*x^(2*n)/(2*n).factorial)*moment a n)
        (∫ u in (-1:ℝ)..1, Real.cos (x*u)*(1-u^2)^a) := by
    let w (u : ℝ) := (1-u^2)^a
    have wc : Continuous w := (Real.continuous_rpow_const ha).comp
      (by fun_prop : Continuous (fun u : ℝ => 1-u^2))
    let F (n : ℕ) (u : ℝ) := ((-1:ℝ)^n*(x*u)^(2*n)/(2*n).factorial)*w u
    let b (n : ℕ) (u : ℝ) := (|x|^(2*n)/(2*n).factorial)*w u
    have hb (u : ℝ) : HasSum (fun n => b n u) (Real.cosh |x| * w u) :=
      (Real.hasSum_cosh |x|).mul_right _
    have hsum : HasSum (fun n => ∫ u in (-1:ℝ)..1, F n u)
        (∫ u in (-1:ℝ)..1, Real.cos (x*u)*w u) := by
      apply intervalIntegral.hasSum_integral_of_dominated_convergence b
      · intro n
        exact (by dsimp [F]; fun_prop : Continuous (F n)).aestronglyMeasurable
      · intro n
        filter_upwards [] with u hu
        rw [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hu
        have hu' : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le,hu.2⟩
        have hbase : 0 ≤ 1-u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ u+1 by linarith [hu.1])]
        have hw : 0 ≤ w u := Real.rpow_nonneg hbase _
        simp only [F,b,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,one_mul,
          abs_of_nonneg hw,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (2*n).factorial)]
        gcongr
        exact mul_le_of_le_one_right (abs_nonneg _) hu'
      · exact Filter.Eventually.of_forall (fun u _ => (hb u).summable)
      · convert (wc.intervalIntegrable (μ:=volume) (-1:ℝ) 1).const_mul (Real.cosh |x|) using 1
        exact funext (fun u => (hb u).tsum_eq)
      · exact Filter.Eventually.of_forall (fun u _ => (Real.hasSum_cos (x*u)).mul_right (w u))
    convert hsum using 1
    funext n
    dsimp only [F,moment]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    dsimp [w]
    rw [mul_pow]
    ring

  let a := ((d:ℝ)-3)/2
  have hd' : 3 ≤ (d:ℝ) := by exact_mod_cast hd
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hw := (cosine_moments a t ha).div_const (moment a 0)
  have hc := coordinate_cos_series j μ hsphere t
  have hm (k : ℕ) : (∫ x, (x j)^(2*k) ∂μ) = moment a k / moment a 0 := by
    apply (eq_div_iff (mass_positive a ha).ne').mpr
    apply sphere_moment_of_recurrence j μ hsphere hinv
    intro n
    rw [show (d:ℝ)+2*(n:ℝ) = 2*n+2*a+3 by dsimp [a]; ring]
    exact moment_recurrence a ha n
  have hx : HasSum (fun n : ℕ ↦ ((-1:ℝ)^n*t^(2*n)/(2*n).factorial * moment a n) / moment a 0)
      (∫ x, Real.cos (t*x j) ∂μ) := by
    convert hc using 1
    funext n
    rw [hm, mul_div_assoc]
  simpa [moment,a] using hx.unique hw

theorem sphere_cosine_projection {d : ℕ} (j : Fin d) (hd : 3 ≤ d)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hsphere : ∀ᵐ x ∂μ, ‖x‖=1)
    (hinv : ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      MeasurePreserving e μ μ) (t : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    (∫ x, Real.cos (t*inner ℝ v x) ∂μ) =
      (∫ u in (-1:ℝ)..1, Real.cos ((t*‖v‖)*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
      (∫ u in (-1:ℝ)..1, (1-u^2)^(((d:ℝ)-3)/2)) := by
  let w : EuclideanSpace ℝ (Fin d) := ‖v‖ • EuclideanSpace.single j 1
  have he : ‖v‖ = ‖w‖ := by simp [w,norm_smul,EuclideanSpace.single,PiLp.norm_single]
  let g := (ℝ ∙ (v-w))ᗮ.reflection
  have hg : g v = w := Submodule.reflection_sub he
  have hmap := (hinv g).integral_comp g.toHomeomorph.measurableEmbedding
    (fun x ↦ Real.cos (t*inner ℝ w x))
  simp only [← hg,g.inner_map_map] at hmap
  calc (∫ x, Real.cos (t*inner ℝ v x) ∂μ) = ∫ x, Real.cos (t*inner ℝ w x) ∂μ := by
         simpa only [hg] using hmap
       _ = ∫ x, Real.cos ((t*‖v‖)*x j) ∂μ := by
         simp [w,real_inner_smul_left,EuclideanSpace.inner_single_left,mul_assoc]
       _ = _ := sphere_cosine_marginal j hd μ hsphere hinv _

end Davies704ShellR2.SphereMoment
end

section
open Matrix Set Filter Topology Submodule EuclideanSpace WithLp
open scoped InnerProductSpace

namespace Davies704ShellR2.Radial

theorem rational_orthogonal_dense (d : ℕ) :
    Dense {M : Matrix.unitaryGroup (Fin d) ℝ | ∀ i j, ∃ q : ℚ, M.val i j = (q:ℝ)} := by
  classical

  let matrixRepresentation (d : ℕ) : ((EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin d))) ≃* (Matrix.unitaryGroup (Fin d) ℝ) :=
    let h := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).symm
    let s : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) ≃⋆* Matrix (Fin d) (Fin d) ℝ :=
      { h.toAlgEquiv.toRingEquiv.toMulEquiv with map_star' := fun x => h.map_star' x }
    Unitary.linearIsometryEquiv.symm.trans (Unitary.mapEquiv s).toMulEquiv

  have representation_apply (d : ℕ) (e : (EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin d))) (x : (EuclideanSpace ℝ (Fin d))) :
      Matrix.toEuclideanCLM (𝕜 := ℝ) ((matrixRepresentation d e).val) x = e x := by
    let h := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)
    change h (h.symm _) x = _
    rw [StarAlgEquiv.apply_symm_apply]
    rfl

  have reflection_entry (d : ℕ) (v : (EuclideanSpace ℝ (Fin d))) (i j : Fin d) :
      ((matrixRepresentation d ((ℝ ∙ v)ᗮ.reflection)).val i j) =
        (if i=j then 1 else 0) - 2*v i*v j/(∑ k, (v k)^2) := by
    let g := (ℝ ∙ v)ᗮ.reflection
    have q := congrArg (fun y : (EuclideanSpace ℝ (Fin d)) => y i) (representation_apply d g (EuclideanSpace.single j 1))
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply] at q
    simp only [Matrix.ofLp_toEuclideanCLM, EuclideanSpace.single, PiLp.ofLp_single, Matrix.mulVec_single,
      MulOpposite.op_one, one_smul, Matrix.col_apply, PiLp.neg_apply, PiLp.sub_apply,
      PiLp.single_apply, EuclideanSpace.inner_single_right, one_mul,
      RCLike.ofReal_real_eq_id, id_eq, starRingEnd_apply, star_trivial, EuclideanSpace.real_norm_sq_eq,
      two_nsmul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at q
    change _ = _ at q
    rw [q]
    ring

  let rationalEntries (d : ℕ) : Submonoid ((Matrix.unitaryGroup (Fin d) ℝ)) := {
    carrier := {M | ∀ i j, ∃ q : ℚ, M.val i j = (q:ℝ)}
    one_mem' := by
      intro i j
      use if i=j then 1 else 0
      by_cases h : i=j <;> simp [h]
    mul_mem' := by
      intro a b ha hb i j
      choose r hr using ha
      choose s hs using hb
      refine ⟨∑ k, r i k * s k j, ?_⟩
      change (∑ k, a.val i k * b.val k j) = _
      simp [hr,hs]
  }

  let R := rationalEntries d
  let I := matrixRepresentation d
  have refl (v : (EuclideanSpace ℝ (Fin d))) : I ((ℝ ∙ v)ᗮ.reflection) ∈ R.topologicalClosure := by
    by_cases hv : v = 0
    · subst v
      have he : ((ℝ ∙ (0 : (EuclideanSpace ℝ (Fin d))))ᗮ.reflection) = 1 := by
        simp only [span_zero_singleton, bot_orthogonal_eq_top]
        exact LinearIsometryEquiv.ext fun y => Submodule.reflection_mem_subspace_eq_self (by simp)
      rw [he, map_one]
      exact R.topologicalClosure.one_mem
    choose q hq using fun i : Fin d => Real.exists_seq_rat_strictMono_tendsto (v i)
    let V (n : ℕ) : (EuclideanSpace ℝ (Fin d)) := toLp 2 fun i => (q i n : ℝ)
    let M (n : ℕ) := I ((ℝ ∙ V n)ᗮ.reflection)
    have hcoord (i : Fin d) : Tendsto (fun n => (q i n : ℝ)) atTop (𝓝 (v i)) := (hq i).2.2
    have hden : (∑ i, (v i)^2) ≠ 0 := by
      rw [← EuclideanSpace.real_norm_sq_eq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
    have hlim : Tendsto M atTop (𝓝 (I ((ℝ ∙ v)ᗮ.reflection))) := by
      apply tendsto_subtype_rng.mpr
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_pi_nhds.mpr
      intro j
      simp only [M,I,reflection_entry,V]
      exact tendsto_const_nhds.sub
        (((tendsto_const_nhds.mul (hcoord i)).mul (hcoord j)).div
          (tendsto_finsetSum _ fun k _ => (hcoord k).pow 2) hden)
    apply mem_closure_of_tendsto hlim (Eventually.of_forall ?_)
    intro n i j
    refine ⟨(if i=j then 1 else 0) - 2*q i n*q j n/(∑ k, (q k n)^2), ?_⟩
    simp only [M,I,reflection_entry,V]
    push_cast
    split_ifs <;> norm_num
  intro A
  obtain ⟨u,rfl⟩ := I.surjective A
  obtain ⟨L,_,rfl⟩ := u.reflections_generate_dim
  change I _ ∈ R.topologicalClosure
  rw [map_list_prod]
  apply R.topologicalClosure.list_prod_mem
  intro x hx
  obtain ⟨_,hy,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
  exact refl v

theorem compact_orthogonal (d : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin d) ℝ) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_Icc (a := (-1:ℝ)) (b := 1)).matrix.of_isClosed_subset
  · exact isClosed_unitary
  · intro M hM i j
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using entry_norm_bound_of_unitary hM i j)

end Davies704ShellR2.Radial

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace Davies704ShellR2.Cubature

/-- An equal-weight quadrature rule with every node in an arbitrary dense subset. -/
theorem dense_banach_average {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure X) [IsProbabilityMeasure μ]
    (D : Set X) (hD : Dense D) (f : C(X,E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ u : Fin n → X, (∀ i, u i ∈ D) ∧
      ‖(n:ℝ)⁻¹ • (∑ i, f (u i)) - ∫ x, f x ∂μ‖ < ε := by
  classical
  let laws := fun _ : ℕ => μ
  let P := Measure.infinitePi laws
  let F (i : ℕ) (ω : ℕ → X) := f (ω i)
  have hf : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have pre (i : ℕ) : MeasurePreserving (Function.eval i) P μ :=
    measurePreserving_eval_infinitePi laws i
  have hi : iIndepFun F P :=
    iIndepFun_infinitePi (P := laws) (X := fun _ => (f : X → E)) (fun _ => f.continuous.measurable)
  have hL := strong_law_ae F ((pre 0).integrable_comp hf.1 |>.2 hf)
    (fun _ _ hij => hi.indepFun hij)
    (fun i => ((pre i).hasLaw.identDistrib (pre 0).hasLaw).comp f.continuous.measurable)
  have hmean : ∫ w, F 0 w ∂P = ∫ x, f x ∂μ := by
    have q := integral_map ((pre 0).measurable.aemeasurable)
      (f := (f : X → E)) (by rw [(pre 0).map_eq]; exact hf.1)
    simpa [(pre 0).map_eq, F, Function.eval] using q.symm
  rw [hmean] at hL
  obtain ⟨ω, hω⟩ := hL.exists
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hω ε hε
  let n := N + 1
  let avg (v : Fin n → X) : E := (n:ℝ)⁻¹ • ∑ i, f (v i)
  have havg : Continuous avg := by
    dsimp [avg]
    fun_prop
  let U := avg ⁻¹' Metric.ball (∫ x, f x ∂μ) ε
  have hopen : IsOpen U := havg.isOpen_preimage _ Metric.isOpen_ball
  have hne : U.Nonempty := by
    refine ⟨fun i => ω i, ?_⟩
    change dist ((n:ℝ)⁻¹ • ∑ i : Fin n, f (ω (i:ℕ))) (∫ x, f x ∂μ) < ε
    rw [Fin.sum_univ_eq_sum_range (fun i => f (ω i))]
    exact hN n (Nat.le_succ _)
  have hd : Dense ((Set.univ : Set (Fin n)).pi (fun _ => D)) := dense_pi _ fun _ _ => hD
  obtain ⟨v, hv, hvU⟩ := hd.exists_mem_open hopen hne
  exact ⟨n, Nat.succ_pos _, v, fun i => hv i (Set.mem_univ _),
    by simpa [U, avg, Metric.mem_ball, dist_eq_norm] using hvU⟩

/-- Uniform simultaneous quadrature for a continuous kernel on compact spaces. -/
theorem dense_uniform_average {X T : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace T] [CompactSpace T]
    (μ : Measure X) [IsProbabilityMeasure μ] (D : Set X) (hD : Dense D)
    (K : C(X × T, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ u : Fin n → X, (∀ i, u i ∈ D) ∧
      ∀ t, |(n:ℝ)⁻¹ * (∑ i, K (u i,t)) - ∫ x, K (x,t) ∂μ| < ε := by
  let : MeasurableSpace C(T,ℝ) := borel _
  let : BorelSpace C(T,ℝ) := ⟨rfl⟩
  have hf : Integrable K.curry μ :=
    K.curry.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨n, hn, u, hu, he⟩ := dense_banach_average μ D hD K.curry hε
  refine ⟨n, hn, u, hu, fun t => ?_⟩
  have ht := (ContinuousMap.norm_coe_le_norm
    ((n:ℝ)⁻¹ • (∑ i, K.curry (u i)) - ∫ x, K.curry x ∂μ) t).trans_lt he
  simpa only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.sum_apply,
    ContinuousMap.integral_apply hf, ContinuousMap.curry_apply, smul_eq_mul, Real.norm_eq_abs] using ht

end Davies704ShellR2.Cubature

open MeasureTheory TopologicalSpace
namespace Davies704ShellR2.Radial

/-- One normalized Haar probability on the full orthogonal group works for
all continuous kernels and all compact parameter spaces. -/
theorem haar_rational_cubature (d : ℕ) [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)]
    [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)] {T : Type*} [TopologicalSpace T] [CompactSpace T] :
    ∃ μ : Measure (Matrix.unitaryGroup (Fin d) ℝ), μ.IsHaarMeasure ∧ IsProbabilityMeasure μ ∧
      ∀ K : C(Matrix.unitaryGroup (Fin d) ℝ × T, ℝ), ∀ ε : ℝ, 0 < ε →
        ∃ n : ℕ, 0 < n ∧ ∃ R : Fin n → Matrix.unitaryGroup (Fin d) ℝ,
          (∀ a i j, ∃ q : ℚ, (R a).val i j = (q:ℝ)) ∧
          ∀ t, |(n:ℝ)⁻¹ * (∑ a, K (R a,t)) - ∫ x, K (x,t) ∂μ| < ε := by
  let : CompactSpace (Matrix.unitaryGroup (Fin d) ℝ) := compact_orthogonal d
  let μ : Measure (Matrix.unitaryGroup (Fin d) ℝ) := Measure.haarMeasure ⊤
  let : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  exact ⟨μ, inferInstanceAs (Measure.haarMeasure _).IsHaarMeasure, inferInstance,
    fun K ε hε => Davies704ShellR2.Cubature.dense_uniform_average μ _ (rational_orthogonal_dense d) K hε⟩

end Davies704ShellR2.Radial
end

namespace Davies704ShellR2.Design

section
open Finset Matrix MeasureTheory Set Filter Topology Submodule EuclideanSpace WithLp
open scoped InnerProductSpace Topology Classical
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem comparison_haar_exact {n : ℕ}
    [MeasurableSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ)]
    [BorelSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ)]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin 4) ℝ)]
    (μ : Measure (Matrix.unitaryGroup (Fin (4+n)) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (ν : Measure (Matrix.unitaryGroup (Fin 4) ℝ)) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν]
    (w : Fin (4+n) → ℤ) (u : Fin (4+n) → ℝ) :
  let head4 {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin 4) : R :=
    v (finSumFinEquiv (Sum.inl i))
  let tailN {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin n) : R :=
    v (finSumFinEquiv (Sum.inr i))
  let pairing {I : Type} [Fintype I] (w : I → ℤ) (θ : I → ℝ) : ℝ :=
    2*Real.pi*∑ i, (w i:ℝ)*θ i
  let sqR {I : Type} [Fintype I] (u : I → ℝ) : ℝ := ∑ i, (u i)^2
  let lengthZ {I : Type} [Fintype I] (w : I → ℤ) : ℝ :=
    Real.sqrt (sqR (fun i => (w i:ℝ)))
  let omegaD (d : ℕ) (t : ℝ) : ℝ :=
    (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
    (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
  let comparison {n : ℕ} (w : Fin (4+n) → ℤ) (u : Fin (4+n) → ℝ) : ℝ :=
    Real.cos (pairing (tailN w) (tailN u)) *
      omegaD 4 (lengthZ (head4 w)*Real.sqrt (sqR (head4 u)))
  (∫ A, comparison w (A.val.transpose *ᵥ u) ∂μ) =
        omegaD (4+n) (lengthZ w * Real.sqrt (sqR u)) := by
  classical
  let head4 {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin 4) : R :=
    v (finSumFinEquiv (Sum.inl i))

  let tailN {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin n) : R :=
    v (finSumFinEquiv (Sum.inr i))

  let pairing {I : Type} [Fintype I] (w : I → ℤ) (θ : I → ℝ) : ℝ :=
    2*Real.pi*∑ i, (w i:ℝ)*θ i

  let sqR {I : Type} [Fintype I] (u : I → ℝ) : ℝ := ∑ i, (u i)^2

  let lengthZ {I : Type} [Fintype I] (w : I → ℤ) : ℝ :=
    Real.sqrt (sqR (fun i => (w i:ℝ)))

  let omegaD (d : ℕ) (t : ℝ) : ℝ :=
    (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
    (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))

  let comparison {n : ℕ} (w : Fin (4+n) → ℤ) (u : Fin (4+n) → ℝ) : ℝ :=
    Real.cos (pairing (tailN w) (tailN u)) *
      omegaD 4 (lengthZ (head4 w)*Real.sqrt (sqR (head4 u)))

  let matrixRepresentation (d : ℕ) : ((EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin d))) ≃* (Matrix.unitaryGroup (Fin d) ℝ) :=
    let h := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).symm
    let s : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) ≃⋆* Matrix (Fin d) (Fin d) ℝ :=
      { h.toAlgEquiv.toRingEquiv.toMulEquiv with map_star' := fun x => h.map_star' x }
    Unitary.linearIsometryEquiv.symm.trans (Unitary.mapEquiv s).toMulEquiv

  have representation_apply (d : ℕ) (e : (EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin d))) (x : (EuclideanSpace ℝ (Fin d))) :
      Matrix.toEuclideanCLM (𝕜 := ℝ) ((matrixRepresentation d e).val) x = e x := by
    let h := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)
    change h (h.symm _) x = _
    rw [StarAlgEquiv.apply_symm_apply]
    rfl

  have haar_orbit_law (d : ℕ) [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)]
      [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
      (μ : Measure (Matrix.unitaryGroup (Fin d) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
      (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
      let orbit := fun A : Matrix.unitaryGroup (Fin d) ℝ => Matrix.toEuclideanCLM (𝕜:=ℝ) A.val u
      let ν := μ.map orbit
      IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, ‖x‖ = 1) ∧
        ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), MeasurePreserving e ν ν := by
    let orbit (A : (Matrix.unitaryGroup (Fin d) ℝ)) := Matrix.toEuclideanCLM (𝕜:=ℝ) A.val u
    change IsProbabilityMeasure (μ.map orbit) ∧ _ ∧ _
    have hc : Continuous orbit :=
      (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)
    have hm := hc.measurable
    refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable, ?_, ?_⟩
    · apply (ae_map_iff hm.aemeasurable (by exact measurableSet_eq_fun (by fun_prop) (by fun_prop))).mpr
      apply ae_of_all
      intro A
      obtain ⟨e,rfl⟩ := (matrixRepresentation d).surjective A
      change ‖Matrix.toEuclideanCLM (𝕜:=ℝ) _ u‖ = 1
      rw [representation_apply, e.norm_map, hu]
    · intro e
      let A := matrixRepresentation d e
      have equivariant (B : (Matrix.unitaryGroup (Fin d) ℝ)) : e (orbit B) = orbit (A*B) := by
        change e _ = Matrix.toEuclideanCLM (𝕜:=ℝ) (A.val*B.val) u
        rw [map_mul]
        change e _ = Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (orbit B)
        exact (representation_apply d e _).symm
      refine ⟨e.continuous.measurable, ?_⟩
      change Measure.map e (Measure.map orbit μ) = Measure.map orbit μ
      rw [Measure.map_map e.continuous.measurable hm]
      have hfun : (e ∘ orbit) = orbit ∘ (fun B => A * B) := funext equivariant
      rw [hfun, ← Measure.map_map hm (by fun_prop), map_mul_left_eq_self]

  have transfer_haar_cosine {d : ℕ} (j : Fin d)
      [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
      (μ : Measure (Matrix.unitaryGroup (Fin d) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
      (Φ : ℝ → ℝ)
      (hΦ : ∀ (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν],
        (∀ᵐ x ∂ν, ‖x‖ = 1) →
        (∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), MeasurePreserving e ν ν) →
        ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin d)),
          (∫ x, Real.cos (t * inner ℝ v x) ∂ν) = Φ (t * ‖v‖)) (t : ℝ)
      (w v : EuclideanSpace ℝ (Fin d)) :
      (∫ A, Real.cos (t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w)) ∂μ) =
        Φ (t * ‖w‖ * ‖v‖) := by
    obtain ⟨u, hu, hwu⟩ : ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖=1 ∧ ‖w‖ • u = w := by
      by_cases hw : w = 0
      · refine ⟨EuclideanSpace.single j 1, ?_, by simp [hw]⟩
        simp [EuclideanSpace.single, PiLp.norm_single]
      · exact ⟨NormedSpace.normalize w, NormedSpace.norm_normalize hw, NormedSpace.norm_smul_normalize w⟩
    let orbit (A : Matrix.unitaryGroup (Fin d) ℝ) := Matrix.toEuclideanCLM (𝕜:=ℝ) A.val u
    have hc : Continuous orbit :=
      (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)
    obtain ⟨hn, hs, hi⟩ := haar_orbit_law d μ u hu
    let : IsProbabilityMeasure (μ.map orbit) := hn
    have h := hΦ (μ.map orbit) hs hi (t * ‖w‖) v
    rw [integral_map hc.measurable.aemeasurable (by fun_prop)] at h
    convert h using 1
    apply integral_congr_ae
    filter_upwards with A
    congr 1
    calc _ = t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (‖w‖ • u)) := by rw [hwu]
         _ = _ := by rw [map_smul,real_inner_smul_right]; dsimp [orbit]; ring

  have fixed_radius_mixture {d : ℕ}
      [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
      {S : Type} [MeasurableSpace S] [TopologicalSpace S] [BorelSpace S] [SecondCountableTopology S]
      (μ : Measure (Matrix.unitaryGroup (Fin d) ℝ)) [IsProbabilityMeasure μ]
      (ν : Measure S) [IsProbabilityMeasure ν] (f : C(S, EuclideanSpace ℝ (Fin d)))
      (r c : ℝ) (hr : ∀ s, ‖f s‖ = r) (t : ℝ) (v : EuclideanSpace ℝ (Fin d))
      (h : ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ = r →
        (∫ A, Real.cos (t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w)) ∂μ) = c) :
      (∫ A, (∫ s, Real.cos (t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (f s))) ∂ν) ∂μ) = c := by
    let K (A : Matrix.unitaryGroup (Fin d) ℝ) (s : S) :=
      Real.cos (t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (f s)))
    have hc : Continuous (Function.uncurry K) := by
      apply Real.continuous_cos.comp
      apply continuous_const.mul
      apply continuous_const.inner
      apply (PiLp.continuous_toLp 2 _).comp
      exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec
        ((PiLp.continuous_ofLp 2 _).comp (f.continuous.comp continuous_snd))
    have hInt : Integrable (Function.uncurry K) (μ.prod ν) := by
      apply (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
      exact ae_of_all _ fun _ => by simp [K,Function.uncurry,Real.norm_eq_abs,abs_le,Real.neg_one_le_cos,Real.cos_le_one]
    change (∫ A, ∫ s, K A s ∂ν ∂μ) = c
    rw [integral_integral_swap hInt]
    calc _ = ∫ _s, c ∂ν := integral_congr_ae (ae_of_all _ fun s => h _ (hr s))
         _ = c := by simp

  have haar_cosine_transform {d : ℕ} (hd : 3 ≤ d)
      [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
      (μ : Measure (Matrix.unitaryGroup (Fin d) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
      (t : ℝ) (w v : EuclideanSpace ℝ (Fin d)) :
      (∫ A, Real.cos (t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w)) ∂μ) =
        (∫ u in (-1:ℝ)..1, Real.cos ((t*‖w‖*‖v‖)*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
        (∫ u in (-1:ℝ)..1, (1-u^2)^(((d:ℝ)-3)/2)) := by
    let j : Fin d := ⟨0,by omega⟩
    exact transfer_haar_cosine j μ (fun s =>
      (∫ u in (-1:ℝ)..1,Real.cos (s*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
      (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))) (fun ν _ hs hi a b =>
      Davies704ShellR2.SphereMoment.sphere_cosine_projection j hd ν hs hi a b) t w v

  have haar_sine_zero {d : ℕ}
      [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
      (μ : Measure (Matrix.unitaryGroup (Fin d) ℝ)) [μ.IsMulLeftInvariant]
      (t : ℝ) (w v : EuclideanSpace ℝ (Fin d)) :
      (∫ A, Real.sin (t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w)) ∂μ) = 0 := by
    let f (A : Matrix.unitaryGroup (Fin d) ℝ) := Real.sin (t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w))
    let g := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))
    let N := matrixRepresentation d g
    have hN (A : Matrix.unitaryGroup (Fin d) ℝ) : f (N * A) = - f A := by
      have h : Matrix.toEuclideanCLM (𝕜:=ℝ) (N.val * A.val) w = -Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w := by
        rw [map_mul]
        exact representation_apply d g _
      change Real.sin (t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) (N.val * A.val) w)) = _
      rw [h]
      simp [f]
    have h := integral_mul_left_eq_self (μ:=μ) f N
    simp_rw [hN] at h
    rw [integral_neg] at h
    change ∫ A, f A ∂μ = 0
    linarith

  have haar_shifted_cosine {d : ℕ} (hd : 3 ≤ d)
      [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
      (μ : Measure (Matrix.unitaryGroup (Fin d) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
      (b t : ℝ) (w v : EuclideanSpace ℝ (Fin d)) :
      (∫ A, Real.cos (b+t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w)) ∂μ) =
        Real.cos b * ((∫ u in (-1:ℝ)..1, Real.cos ((t*‖w‖*‖v‖)*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
        (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))) := by
    let p (A : Matrix.unitaryGroup (Fin d) ℝ) := t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w)
    have hcont : Continuous p := continuous_const.mul (continuous_const.inner <|
      (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const))
    have hcos : Integrable (fun A => Real.cos (p A)) μ :=
      (integrable_const (1:ℝ)).mono' (Real.continuous_cos.comp hcont).aestronglyMeasurable <|
        ae_of_all _ fun A => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (p A)
    have hsin : Integrable (fun A => Real.sin (p A)) μ :=
      (integrable_const (1:ℝ)).mono' (Real.continuous_sin.comp hcont).aestronglyMeasurable <|
        ae_of_all _ fun A => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (p A)
    change (∫ A, Real.cos (b+p A) ∂μ) = _
    simp_rw [Real.cos_add]
    rw [integral_sub (hcos.const_mul _) (hsin.const_mul _),integral_const_mul,integral_const_mul]
    dsimp only [p]
    rw [haar_cosine_transform hd,haar_sine_zero,mul_zero,sub_zero]

  let joinBlocks {n : ℕ} (a : Fin 4 → ℝ) (b : Fin n → ℝ) (i : Fin (4+n)) : ℝ :=
    Sum.elim a b (finSumFinEquiv.symm i)

  have sum_blocks {n : ℕ} (f : Fin (4+n) → ℝ) :
      ∑ i, f i = ∑ i, head4 f i + ∑ i, tailN f i := by
    rw [← finSumFinEquiv.sum_comp f]
    simp [Fintype.sum_sum_type, head4, tailN]

  have join_dot {n : ℕ} (h : Fin 4 → ℝ) (b : Fin n → ℝ) (z : Fin (4+n) → ℝ) :
      inner ℝ (toLp 2 z) (toLp 2 (joinBlocks h b)) =
        (∑ i, head4 z i*h i) + (∑ i, tailN z i*b i) := by
    rw [PiLp.inner_apply, sum_blocks]
    simp [joinBlocks,head4,tailN,mul_comm]

  have join_norm {n : ℕ} (h : Fin 4 → ℝ) (b : Fin n → ℝ) :
      ‖(toLp 2 (joinBlocks h b) : EuclideanSpace ℝ (Fin (4+n)))‖^2 =
        (∑ i, (h i)^2) + ∑ i, (b i)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sum_blocks]
    simp [joinBlocks,head4,tailN]

  have norm_cast_vec {d : ℕ} (w : Fin d → ℤ) :
      ‖(toLp 2 (fun i => (w i:ℝ)) : EuclideanSpace ℝ (Fin d))‖ = lengthZ w := by
    dsimp only [lengthZ,sqR]
    rw [← EuclideanSpace.real_norm_sq_eq (toLp 2 (fun i => (w i:ℝ))), Real.sqrt_sq (norm_nonneg _)]

  have norm_real_vec {d : ℕ} (u : Fin d → ℝ) :
      ‖(toLp 2 u : EuclideanSpace ℝ (Fin d))‖ = Real.sqrt (sqR u) := by
    dsimp only [sqR]
    rw [← EuclideanSpace.real_norm_sq_eq (toLp 2 u), Real.sqrt_sq (norm_nonneg _)]

  have comparison_haar_exact {n : ℕ}
      [MeasurableSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ)]
      [BorelSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ)]
      [MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin 4) ℝ)]
      (μ : Measure (Matrix.unitaryGroup (Fin (4+n)) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
      (ν : Measure (Matrix.unitaryGroup (Fin 4) ℝ)) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν]
      (w : Fin (4+n) → ℤ) (u : Fin (4+n) → ℝ) :
      (∫ A, comparison w (A.val.transpose *ᵥ u) ∂μ) =
        omegaD (4+n) (lengthZ w * Real.sqrt (sqR u)) := by
    let w₄ : EuclideanSpace ℝ (Fin 4) := toLp 2 fun i => ((head4 (R:=ℤ) w i:ℤ):ℝ)
    let V (R : Matrix.unitaryGroup (Fin 4) ℝ) :=
      Matrix.toEuclideanCLM (𝕜:=ℝ) R.val w₄
    let Y (R : Matrix.unitaryGroup (Fin 4) ℝ) : EuclideanSpace ℝ (Fin (4+n)) :=
      toLp 2 <| joinBlocks (V R).ofLp (fun i => ((tailN (R:=ℤ) w i:ℤ):ℝ))
    have hV : Continuous V :=
      (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)
    have hY : Continuous Y := by
      apply (PiLp.continuous_toLp 2 _).comp
      apply continuous_pi
      intro i
      change Continuous (fun R => Sum.elim (V R).ofLp (fun k => ((tailN (R:=ℤ) w k:ℤ):ℝ)) (finSumFinEquiv.symm i))
      cases finSumFinEquiv.symm i with
      | inl k => exact (continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp hV)
      | inr k => exact continuous_const
    have hnorm (R : Matrix.unitaryGroup (Fin 4) ℝ) : ‖Y R‖ = lengthZ w := by
      have hv : ‖V R‖ = ‖w₄‖ := by
        obtain ⟨e,rfl⟩ := (matrixRepresentation 4).surjective R
        change ‖Matrix.toEuclideanCLM (𝕜:=ℝ) _ w₄‖ = _
        rw [representation_apply, e.norm_map]
      rw [← norm_cast_vec]
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [show ‖Y R‖^2 = _ from join_norm _ _, ← EuclideanSpace.real_norm_sq_eq, hv,
        EuclideanSpace.real_norm_sq_eq w₄, EuclideanSpace.real_norm_sq_eq, sum_blocks]
    let c := omegaD (4+n) (lengthZ w * Real.sqrt (sqR u))
    let : SecondCountableTopology (Matrix (Fin 4) (Fin 4) ℝ) :=
      inferInstanceAs (SecondCountableTopology (Fin 4 → Fin 4 → ℝ))
    let : SecondCountableTopology (Matrix.unitaryGroup (Fin 4) ℝ) :=
      (show Topology.IsEmbedding (fun R : Matrix.unitaryGroup (Fin 4) ℝ => (R.val : Matrix (Fin 4) (Fin 4) ℝ)) from ⟨⟨rfl⟩, Subtype.val_injective⟩).secondCountableTopology
    have hmix := fixed_radius_mixture μ ν (⟨Y,hY⟩ : C(_, _)) (lengthZ w) c hnorm
      (2*Real.pi) (toLp 2 u) (fun x hx => by
        rw [haar_cosine_transform (by omega : 3 ≤ 4+n),hx,norm_real_vec]
        simp only [c,omegaD,mul_assoc])
    change (∫ A, comparison w (A.val.transpose *ᵥ u) ∂μ) = c
    rw [← hmix]
    apply integral_congr_ae
    filter_upwards with A
    let z := A.val.transpose *ᵥ u
    let b := pairing (tailN w) (tailN z)
    let v₄ : EuclideanSpace ℝ (Fin 4) := toLp 2 (head4 z)
    have hphase (R : Matrix.unitaryGroup (Fin 4) ℝ) :
        (2*Real.pi) * inner ℝ (toLp 2 u) (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (Y R)) =
        b+(2*Real.pi)*inner ℝ v₄ (V R) := by
      have htranspose : inner ℝ (toLp 2 u) (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (Y R)) =
          inner ℝ (toLp 2 z) (Y R) := by
        rw [Matrix.inner_toEuclideanCLM,EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, z]
        exact (Matrix.dotProduct_transpose_mulVec A.val (Y R).ofLp u).symm
      rw [htranspose,show inner ℝ (toLp 2 z) (Y R) = _ from join_dot _ _ _]
      dsimp [b,pairing,v₄]
      rw [PiLp.inner_apply]
      simp only [Real.inner_apply]
      simp_rw [mul_comm (tailN z _) ((tailN (R:=ℤ) w _:ℤ):ℝ)]
      ring
    change comparison w z = ∫ R, Real.cos ((2*Real.pi)*inner ℝ (toLp 2 u)
       (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (Y R))) ∂ν
    simp_rw [hphase]
    rw [show (∫ R, Real.cos (b+2*Real.pi*inner ℝ v₄ (V R)) ∂ν) = _ from
      haar_shifted_cosine (by decide : 3 ≤ 4) ν b (2*Real.pi) w₄ v₄]
    simp only [comparison,b,omegaD,w₄,v₄,norm_real_vec,lengthZ,mul_assoc]

  exact comparison_haar_exact μ ν w u
end

section
open Finset Matrix MeasureTheory Set Filter Topology TopologicalSpace Davies704ShellR2.Radial
open scoped Classical Topology
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem bounded_angular :
  let head4 {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin 4) : R :=
    v (finSumFinEquiv (Sum.inl i))
  let tailN {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin n) : R :=
    v (finSumFinEquiv (Sum.inr i))
  let pairing {I : Type} [Fintype I] (w : I → ℤ) (θ : I → ℝ) : ℝ :=
    2*Real.pi*∑ i, (w i:ℝ)*θ i
  let avg {I : Type} [Fintype I] (f : I → ℝ) : ℝ :=
    (1/(Fintype.card I:ℝ))*∑ i, f i
  let pull {I : Type} [Fintype I] (A : Matrix I I ℤ) (θ : I → ℝ) (j : I) : ℝ :=
    ∑ i, (A i j:ℝ)*θ i
  let sim {I : Type} [Fintype I] (p : ℕ) (A : Matrix I I ℤ) : Prop :=
    ∀ w : I → ℤ, (∑ i, ((A *ᵥ w) i:ℝ)^2) = (p:ℝ)^2*(∑ i, (w i:ℝ)^2)
  let sqR {I : Type} [Fintype I] (u : I → ℝ) : ℝ := ∑ i, (u i)^2
  let lengthZ {I : Type} [Fintype I] (w : I → ℤ) : ℝ :=
    Real.sqrt (sqR (fun i => (w i:ℝ)))
  let omegaD (d : ℕ) (t : ℝ) : ℝ :=
    (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
    (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
  let comparison {n : ℕ} (w : Fin (4+n) → ℤ) (u : Fin (4+n) → ℝ) : ℝ :=
    Real.cos (pairing (tailN w) (tailN u)) *
      omegaD 4 (lengthZ (head4 w)*Real.sqrt (sqR (head4 u)))
  let BoundedAngular : Prop := ∀ n : ℕ, 0 < n → ∀ L J : ℕ, 0 < L → 0 < J →
      ∀ A : Fin J → Matrix (Fin (4+n)) (Fin (4+n)) ℤ, (∀ l, sim L (A l)) →
      ∀ W : Finset (Fin (4+n) → ℤ), ∀ T e : ℝ, 0 < T → 0 < e →
      ∃ (k : ℕ) (H : Fin k → Matrix.unitaryGroup (Fin (4+n)) ℝ), 0 < k ∧
        (∀ i s t, ∃ q : ℚ, (H i).val s t=(q:ℝ)) ∧
        ∀ u : Fin (4+n) → ℝ, sqR u ≤ T → ∀ w ∈ W,
          |avg (fun i => avg (fun l => comparison w (pull (A l) ((H i).val.transpose *ᵥ u)))) -
           omegaD (4+n) (lengthZ w*(L*Real.sqrt (sqR u)))| ≤ e
  BoundedAngular := by
  classical
  let head4 {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin 4) : R :=
    v (finSumFinEquiv (Sum.inl i))

  let tailN {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin n) : R :=
    v (finSumFinEquiv (Sum.inr i))

  let pairing {I : Type} [Fintype I] (w : I → ℤ) (θ : I → ℝ) : ℝ :=
    2*Real.pi*∑ i, (w i:ℝ)*θ i

  let avg {I : Type} [Fintype I] (f : I → ℝ) : ℝ :=
    (1/(Fintype.card I:ℝ))*∑ i, f i

  let pull {I : Type} [Fintype I] (A : Matrix I I ℤ) (θ : I → ℝ) (j : I) : ℝ :=
    ∑ i, (A i j:ℝ)*θ i

  let sim {I : Type} [Fintype I] (p : ℕ) (A : Matrix I I ℤ) : Prop :=
    ∀ w : I → ℤ, (∑ i, ((A *ᵥ w) i:ℝ)^2) = (p:ℝ)^2*(∑ i, (w i:ℝ)^2)

  let sqR {I : Type} [Fintype I] (u : I → ℝ) : ℝ := ∑ i, (u i)^2

  let lengthZ {I : Type} [Fintype I] (w : I → ℤ) : ℝ :=
    Real.sqrt (sqR (fun i => (w i:ℝ)))

  let omegaD (d : ℕ) (t : ℝ) : ℝ :=
    (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
    (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))

  let comparison {n : ℕ} (w : Fin (4+n) → ℤ) (u : Fin (4+n) → ℝ) : ℝ :=
    Real.cos (pairing (tailN w) (tailN u)) *
      omegaD 4 (lengthZ (head4 w)*Real.sqrt (sqR (head4 u)))

  have integral_gram {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℤ) (L : ℕ)
      (h : ∀ w : I → ℤ, (∑ t, ((A *ᵥ w) t)^2)=(L:ℤ)^2 * ∑ t, (w t)^2) :
      A.transpose * A = (L:ℤ)^2 • (1:Matrix I I ℤ) := by
    classical
    have pair (x y : I → ℤ) :
        (∑ t, (A *ᵥ x) t*(A *ᵥ y) t) = (L:ℤ)^2*∑ t, x t*y t := by
      have e := h (x+y)
      rw [Matrix.mulVec_add] at e
      simp only [Pi.add_apply,add_sq,Finset.sum_add_distrib] at e
      have hx := h x
      have hy := h y
      simp_rw [mul_assoc (2:ℤ),← Finset.mul_sum] at e
      nlinarith only [e,hx,hy]
    ext i j
    have e := pair (Pi.single i 1) (Pi.single j 1)
    simp only [Matrix.mulVec_single_one,Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply] at *
    have single : (∑ t, Pi.single i (1:ℤ) t * Pi.single j (1:ℤ) t) =
        (if i=j then (1:ℤ) else 0) := by
      rw [Finset.sum_eq_single i]
      · by_cases h : i=j <;> simp [h]
      · intro x _ hx
        simp [Pi.single_eq_of_ne hx]
      · simp
    simpa only [single,Matrix.col_apply] using e

  have normalize_integral_sim {I : Type} [Fintype I] [DecidableEq I]
      (A : Matrix I I ℤ) (L : ℕ) (hL : 0 < L)
      (h : ∀ w : I → ℤ, (∑ t, ((A *ᵥ w) t)^2)=(L:ℤ)^2 * ∑ t, (w t)^2) :
      ∃ O : Matrix.unitaryGroup I ℝ, ∀ i j, (O.val i j)=(A i j:ℝ)/L := by
    classical
    let O := Matrix.of (fun i j => (A i j:ℝ)/L)
    refine ⟨⟨O,Matrix.mem_unitaryGroup_iff'.mpr ?_⟩,fun _ _ => rfl⟩
    have g := integral_gram A L h
    ext i j
    have e := congrArg (fun M : Matrix I I ℤ => M i j) g
    change (∑ t, (A t i:ℤ)*(A t j:ℤ))=(L:ℤ)^2 * (if i=j then 1 else 0) at e
    have er : (∑ t, (A t i:ℝ)*(A t j:ℝ))=(L:ℝ)^2 * (if i=j then 1 else 0) := by exact_mod_cast e
    simp only [Matrix.mul_apply,Matrix.star_apply,star_trivial,Matrix.one_apply,O,Matrix.of_apply]
    simp_rw [div_mul_div_comm,← sum_div]
    rw [er]
    have hl : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp

  let BoundedAngular : Prop := ∀ n : ℕ, 0 < n → ∀ L J : ℕ, 0 < L → 0 < J →
      ∀ A : Fin J → Matrix (Fin (4+n)) (Fin (4+n)) ℤ, (∀ l, sim L (A l)) →
      ∀ W : Finset (Fin (4+n) → ℤ), ∀ T e : ℝ, 0 < T → 0 < e →
      ∃ (k : ℕ) (H : Fin k → Matrix.unitaryGroup (Fin (4+n)) ℝ), 0 < k ∧
        (∀ i s t, ∃ q : ℚ, (H i).val s t=(q:ℝ)) ∧
        ∀ u : Fin (4+n) → ℝ, sqR u ≤ T → ∀ w ∈ W,
          |avg (fun i => avg (fun l => comparison w (pull (A l) ((H i).val.transpose *ᵥ u)))) -
           omegaD (4+n) (lengthZ w*(L*Real.sqrt (sqR u)))| ≤ e

  have right_normalized_haar {G : Type} [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G]
      [BorelSpace G] [SecondCountableTopology G] (μ : Measure G)
      [μ.IsHaarMeasure] [IsProbabilityMeasure μ] : μ.IsMulRightInvariant := by
    constructor
    intro g
    let : IsProbabilityMeasure (μ.map (fun x => x*g)) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    calc
      μ.map (fun x => x*g) = Measure.haarMeasure ⊤ :=
        ((Measure.haarMeasure_eq_iff ⊤ _).mpr (by simp)).symm
      _ = μ := (Measure.haarMeasure_eq_iff ⊤ _).mpr (by simp)

  have pull_normalized {d : ℕ} (L : ℕ) (hL : 0 < L)
      (A : Matrix (Fin d) (Fin d) ℤ) (O H : Matrix.unitaryGroup (Fin d) ℝ)
      (hO : ∀ i j, O.val i j = (A i j:ℝ)/L) (u : Fin d → ℝ) :
      pull A (H.val.transpose *ᵥ u) = (H*O).val.transpose *ᵥ ((L:ℝ) • u) := by
    change _ = (H.val * O.val).transpose *ᵥ ((L:ℝ) • u)
    rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec,Matrix.mulVec_smul,Matrix.mulVec_smul]
    funext j
    change (∑ i, (A i j:ℝ)*((H.val.transpose *ᵥ u) i)) =
      (L:ℝ) * ∑ i, O.val i j*((H.val.transpose *ᵥ u) i)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hO]
    field_simp [show (L:ℝ) ≠ 0 by exact_mod_cast hL.ne']

  have sqR_scalar {d : ℕ} (s : ℝ) (hs : 0 ≤ s) (u : Fin d → ℝ) :
      Real.sqrt (sqR (s • u)) = s*Real.sqrt (sqR u) := by
    dsimp only [sqR]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ←Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs]

  have comparison_pull_haar {n : ℕ}
      [MeasurableSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ)]
      [MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin 4) ℝ)]
      (μ : Measure (Matrix.unitaryGroup (Fin (4+n)) ℝ))
      [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
      (ν : Measure (Matrix.unitaryGroup (Fin 4) ℝ)) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν]
      (L : ℕ) (hL : 0 < L) (A : Matrix (Fin (4+n)) (Fin (4+n)) ℤ)
      (hA : sim L A) (w : Fin (4+n) → ℤ) (u : Fin (4+n) → ℝ) :
      (∫ H, comparison w (pull A (H.val.transpose *ᵥ u)) ∂μ) =
        omegaD (4+n) (lengthZ w*(L*Real.sqrt (sqR u))) := by
    let : CompactSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ) := compact_orthogonal _
    let : SecondCountableTopology (Matrix (Fin (4+n)) (Fin (4+n)) ℝ) :=
      inferInstanceAs (SecondCountableTopology (Fin (4+n) → Fin (4+n) → ℝ))
    let : SecondCountableTopology (Matrix.unitaryGroup (Fin (4+n)) ℝ) :=
      (show Topology.IsEmbedding (fun R : Matrix.unitaryGroup (Fin (4+n)) ℝ => (R.val : Matrix (Fin (4+n)) (Fin (4+n)) ℝ)) from ⟨⟨rfl⟩, Subtype.val_injective⟩).secondCountableTopology
    let : μ.IsMulRightInvariant := right_normalized_haar μ
    obtain ⟨O,hO⟩ := normalize_integral_sim A L hL (fun z => by exact_mod_cast hA z)
    simp_rw [pull_normalized L hL A O _ hO]
    rw [show (∫ H, comparison w ((H*O).val.transpose *ᵥ ((L:ℝ) • u)) ∂μ) = _ from
      integral_mul_right_eq_self (fun H : Matrix.unitaryGroup (Fin (4+n)) ℝ =>
        comparison w (H.val.transpose *ᵥ ((L:ℝ) • u))) O]
    rw [comparison_haar_exact μ ν, sqR_scalar _ (by positivity)]

  have continuous_omega_four : Continuous (omegaD 4) := by
    dsimp only [omegaD]
    apply Continuous.div_const
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    change Continuous (fun z : ℝ × ℝ => Real.cos (2*Real.pi*z.1*z.2) *
      (1-z.2^2)^((((4:ℕ):ℝ)-3)/2))
    apply Continuous.mul
    · fun_prop
    · exact (Real.continuous_rpow_const (by norm_num : 0 ≤ (((4:ℕ):ℝ)-3)/2)).comp (by fun_prop)

  have continuous_comparison_family {n : ℕ} {P : Type} [TopologicalSpace P]
      (w : P → Fin (4+n) → ℤ) (v : P → Fin (4+n) → ℝ)
      (hw : Continuous w) (hv : Continuous v) : Continuous (fun p => comparison (w p) (v p)) := by
    dsimp only [comparison,pairing,sqR,lengthZ,head4,tailN]
    apply Continuous.mul
    · fun_prop
    · apply continuous_omega_four.comp
      fun_prop

  have bounded_angular : BoundedAngular := by
    classical
    intro n hn L J hL hJ A hA W T e hT he
    let M := Real.sqrt T
    let P := ↥W × (Fin (4+n) → ↥(Set.Icc (-M) M))
    let : CompactSpace ↥(Set.Icc (-M) M) := isCompact_iff_compactSpace.mp isCompact_Icc
    let : CompactSpace P := inferInstanceAs (CompactSpace (↥W × (Fin (4+n) → ↥(Set.Icc (-M) M))))
    let G := Matrix.unitaryGroup (Fin (4+n)) ℝ
    let : MeasurableSpace G := borel _
    let : BorelSpace G := ⟨rfl⟩
    let : CompactSpace G := compact_orthogonal _
    let : MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℝ) := borel _
    let : BorelSpace (Matrix.unitaryGroup (Fin 4) ℝ) := ⟨rfl⟩
    let : CompactSpace (Matrix.unitaryGroup (Fin 4) ℝ) := compact_orthogonal _
    let ν : Measure (Matrix.unitaryGroup (Fin 4) ℝ) := Measure.haarMeasure ⊤
    let : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self⟩
    let U (p : P) (i : Fin (4+n)) : ℝ := (p.2 i).val
    have hU : Continuous U := continuous_pi fun i => continuous_subtype_val.comp
      ((continuous_apply i).comp continuous_snd)
    let F (l : Fin J) (z : G × P) := comparison z.2.1.val (pull (A l) (z.1.val.transpose *ᵥ U z.2))
    have hF (l : Fin J) : Continuous (F l) := by
      apply continuous_comparison_family (n:=n) (P:=G × P)
        (fun z : G × P => z.2.1.val) (fun z : G × P => pull (A l) (z.1.val.transpose *ᵥ U z.2))
      · exact continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
      · have hm : Continuous (fun z : G × P => z.1.val.transpose *ᵥ U z.2) :=
          (continuous_subtype_val.comp continuous_fst).matrix_transpose.matrix_mulVec (hU.comp continuous_snd)
        dsimp only [pull]
        fun_prop
    let K : C(G × P,ℝ) := ⟨fun z => avg (fun l => F l z),by
      exact continuous_const.mul (continuous_finsetSum _ fun l _ => hF l)⟩
    obtain ⟨μ,hμ,hprob,hsample⟩ := haar_rational_cubature (T:=P) (4+n)
    let : μ.IsHaarMeasure := hμ
    let : IsProbabilityMeasure μ := hprob
    obtain ⟨k,hk,H,hH,happrox⟩ := hsample K e he
    refine ⟨k,H,hk,hH,?_⟩
    intro u hu w hw
    have hcoord (i : Fin (4+n)) : u i ∈ Set.Icc (-M) M := by
      have hi : (u i)^2 ≤ sqR u :=
        Finset.single_le_sum (s:=Finset.univ) (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
      have ha : |u i| ≤ M := (Real.le_sqrt (abs_nonneg _) hT.le).mpr (by simpa using hi.trans hu)
      exact abs_le.mp ha
    let p : P := (⟨w,hw⟩,fun i => ⟨u i,hcoord i⟩)
    have hm (l : Fin J) : Integrable (fun R : G => F l (R,p)) μ :=
      ((hF l).comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hc : (∫ R, K (R,p) ∂μ) = omegaD (4+n) (lengthZ w*(L*Real.sqrt (sqR u))) := by
      change (∫ R, (1/(Fintype.card (Fin J):ℝ))*∑ l, F l (R,p) ∂μ) = _
      rw [integral_const_mul, integral_finsetSum _ (fun l _ => hm l)]
      have hval (l : Fin J) : (∫ R, F l (R,p) ∂μ) = _ := comparison_pull_haar μ ν L hL (A l) (hA l) w u
      calc
        _ = 1/(Fintype.card (Fin J):ℝ) * ∑ _l : Fin J, omegaD (4+n) (lengthZ w*(L*Real.sqrt (sqR u))) := by
          congr 1
          exact Finset.sum_congr rfl fun l _ => hval l
        _ = _ := by simp [Fintype.card_fin, hJ.ne']
    have ha := (happrox p).le
    rw [hc] at ha
    simpa [K,F,p,U,avg,one_div] using ha

  exact @bounded_angular
end

section
open Polynomial Finset Matrix MeasureTheory Set Filter
open scoped Classical Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem finite_design_of_bounded :
  (let head4 {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin 4) : R :=
      v (finSumFinEquiv (Sum.inl i))
    let tailN {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin n) : R :=
      v (finSumFinEquiv (Sum.inr i))
    let pairing {I : Type} [Fintype I] (w : I → ℤ) (θ : I → ℝ) : ℝ :=
      2*Real.pi*∑ i, (w i:ℝ)*θ i
    let avg {I : Type} [Fintype I] (f : I → ℝ) : ℝ :=
      (1/(Fintype.card I:ℝ))*∑ i, f i
    let pull {I : Type} [Fintype I] (A : Matrix I I ℤ) (θ : I → ℝ) (j : I) : ℝ :=
      ∑ i, (A i j:ℝ)*θ i
    let sim {I : Type} [Fintype I] (p : ℕ) (A : Matrix I I ℤ) : Prop :=
      ∀ w : I → ℤ, (∑ i, ((A *ᵥ w) i:ℝ)^2) = (p:ℝ)^2*(∑ i, (w i:ℝ)^2)
    let sqR {I : Type} [Fintype I] (u : I → ℝ) : ℝ := ∑ i, (u i)^2
    let lengthZ {I : Type} [Fintype I] (w : I → ℤ) : ℝ :=
      Real.sqrt (sqR (fun i => (w i:ℝ)))
    let omegaD (d : ℕ) (t : ℝ) : ℝ :=
      (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
      (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
    let comparison {n : ℕ} (w : Fin (4+n) → ℤ) (u : Fin (4+n) → ℝ) : ℝ :=
      Real.cos (pairing (tailN w) (tailN u)) *
        omegaD 4 (lengthZ (head4 w)*Real.sqrt (sqR (head4 u)))
    ∀ n : ℕ, 0 < n → ∀ L J : ℕ, 0 < L → 0 < J →
        ∀ A : Fin J → Matrix (Fin (4+n)) (Fin (4+n)) ℤ, (∀ l, sim L (A l)) →
        ∀ W : Finset (Fin (4+n) → ℤ), ∀ T e : ℝ, 0 < T → 0 < e →
        ∃ (k : ℕ) (H : Fin k → Matrix.unitaryGroup (Fin (4+n)) ℝ), 0 < k ∧
          (∀ i s t, ∃ q : ℚ, (H i).val s t=(q:ℝ)) ∧
          ∀ u : Fin (4+n) → ℝ, sqR u ≤ T → ∀ w ∈ W,
            |avg (fun i => avg (fun l => comparison w (pull (A l) ((H i).val.transpose *ᵥ u)))) -
             omegaD (4+n) (lengthZ w*(L*Real.sqrt (sqR u)))| ≤ e) →
  (let head4 {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin 4) : R :=
      v (finSumFinEquiv (Sum.inl i))
    let tailN {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin n) : R :=
      v (finSumFinEquiv (Sum.inr i))
    let pairing {I : Type} [Fintype I] (w : I → ℤ) (θ : I → ℝ) : ℝ :=
      2*Real.pi*∑ i, (w i:ℝ)*θ i
    let avg {I : Type} [Fintype I] (f : I → ℝ) : ℝ :=
      (1/(Fintype.card I:ℝ))*∑ i, f i
    let pull {I : Type} [Fintype I] (A : Matrix I I ℤ) (θ : I → ℝ) (j : I) : ℝ :=
      ∑ i, (A i j:ℝ)*θ i
    let sim {I : Type} [Fintype I] (p : ℕ) (A : Matrix I I ℤ) : Prop :=
      ∀ w : I → ℤ, (∑ i, ((A *ᵥ w) i:ℝ)^2) = (p:ℝ)^2*(∑ i, (w i:ℝ)^2)
    let sqR {I : Type} [Fintype I] (u : I → ℝ) : ℝ := ∑ i, (u i)^2
    let lengthZ {I : Type} [Fintype I] (w : I → ℤ) : ℝ :=
      Real.sqrt (sqR (fun i => (w i:ℝ)))
    let omegaD (d : ℕ) (t : ℝ) : ℝ :=
      (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
      (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
    let comparison {n : ℕ} (w : Fin (4+n) → ℤ) (u : Fin (4+n) → ℝ) : ℝ :=
      Real.cos (pairing (tailN w) (tailN u)) *
        omegaD 4 (lengthZ (head4 w)*Real.sqrt (sqR (head4 u)))
    ∀ n : ℕ, 0 < n → ∀ W : Finset (Fin (4+n) → ℤ),
        (∀ w ∈ W, head4 w ≠ 0) → ∀ e : ℝ, 0 < e →
        ∃ (h J : ℕ) (R : Fin J → Matrix (Fin (4+n)) (Fin (4+n)) ℤ), 0 < h ∧ 0 < J ∧
        (∀ i, sim h (R i)) ∧
        (∀ S : Finset (Fin J), e*J < S.card →
          Function.Injective (Matrix.of (fun (j : S) i =>
            ((R j.val i (finSumFinEquiv (Sum.inl (0:Fin 4)))):ℚ))).mulVec) ∧
        ∀ u : Fin (4+n) → ℝ, ∀ w ∈ W, |avg (fun i => comparison w (pull (R i) u)) -
          omegaD (4+n) (lengthZ w*((h:ℝ)*Real.sqrt (sqR u)))| ≤ e) := by
  classical
  intro integralEstimate
  let head4 {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin 4) : R :=
    v (finSumFinEquiv (Sum.inl i))

  let tailN {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin n) : R :=
    v (finSumFinEquiv (Sum.inr i))

  let pairing {I : Type} [Fintype I] (w : I → ℤ) (θ : I → ℝ) : ℝ :=
    2*Real.pi*∑ i, (w i:ℝ)*θ i

  let avg {I : Type} [Fintype I] (f : I → ℝ) : ℝ :=
    (1/(Fintype.card I:ℝ))*∑ i, f i

  let pull {I : Type} [Fintype I] (A : Matrix I I ℤ) (θ : I → ℝ) (j : I) : ℝ :=
    ∑ i, (A i j:ℝ)*θ i

  let sim {I : Type} [Fintype I] (p : ℕ) (A : Matrix I I ℤ) : Prop :=
    ∀ w : I → ℤ, (∑ i, ((A *ᵥ w) i:ℝ)^2) = (p:ℝ)^2*(∑ i, (w i:ℝ)^2)

  have sim_comp {I : Type} [Fintype I] {p q : ℕ} {A B : Matrix I I ℤ}
      (hA : sim p A) (hB : sim q B) : sim (p*q) (A*B) := by
    intro w
    rw [← Matrix.mulVec_mulVec,hA,hB,Nat.cast_mul,mul_pow,mul_assoc]

  have avg_prod {I J : Type} [Fintype I] [Fintype J] (f : I × J → ℝ) :
      avg f = avg (fun i => avg (fun j => f (i,j))) := by
    simp only [avg,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,← mul_sum]
    ring

  have avg_abs_le {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) (a : ℝ)
      (h : ∀ i, |f i| ≤ a) : |avg f| ≤ a := by
    have hp : (0:ℝ) < Fintype.card I := by positivity
    dsimp only [avg]
    rw [abs_mul,abs_of_pos (one_div_pos.mpr hp),one_div,← div_eq_inv_mul,div_le_iff₀ hp]
    calc
      _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : I, a := sum_le_sum (fun i _ => h i)
      _ = _ := by simp [mul_comm]

  let sqR {I : Type} [Fintype I] (u : I → ℝ) : ℝ := ∑ i, (u i)^2

  let lengthZ {I : Type} [Fintype I] (w : I → ℤ) : ℝ :=
    Real.sqrt (sqR (fun i => (w i:ℝ)))

  have sparse_avg {I : Type} [Fintype I] [Nonempty I] (B : Finset I) (e : ℝ) (he : 0 ≤ e)
      (f : I → ℝ) (all : ∀ i, |f i| ≤ 1) (outside : ∀ i ∉ B, |f i| ≤ e)
      (sparse : (B.card:ℝ) ≤ e*Fintype.card I) : |avg f| ≤ 2*e := by
    classical
    have hp : 0 < (Fintype.card I:ℝ) := by positivity
    have point (i : I) : |f i| ≤ e + (if i ∈ B then 1 else 0) := by
      by_cases h : i ∈ B
      · rw [if_pos h]; linarith [all i]
      · simpa [h] using outside i h
    have sum := Finset.sum_le_sum (s:=univ) (fun i _ => point i)
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_boole,
      filter_mem_eq_inter,Finset.univ_inter] at sum
    dsimp only [avg]
    rw [abs_mul,abs_of_pos (one_div_pos.mpr hp),one_div,← div_eq_inv_mul,div_le_iff₀ hp]
    have tri := abs_sum_le_sum_abs (s:=univ) (f:=f)
    nlinarith only [tri,sum,sparse]

  have common_den {ι : Type} [Fintype ι] (r : ι → ℚ) :
      ∃ D : ℕ, 0 < D ∧ ∃ v : ι → ℤ, ∀ i, (v i:ℚ) = D * r i := by
    classical
    let D := ∏ i, (r i).den
    have hp : 0 < D := Finset.prod_pos (fun i _ => (r i).pos)
    refine ⟨D,hp,fun i => (r i).num * (D/(r i).den:ℕ),?_⟩
    intro i
    have hdvd : (r i).den ∣ D := Finset.dvd_prod_of_mem _ (mem_univ i)
    have he : (D/(r i).den:ℕ)*(r i).den = D := Nat.div_mul_cancel hdvd
    have hnum := Rat.num_div_den (r i)
    change (↑((r i).num * ((D / (r i).den:ℕ):ℤ)):ℚ) = D*r i
    simp only [Int.cast_mul,Int.cast_natCast]
    have eQ : ((D/(r i).den:ℕ):ℚ)*((r i).den:ℚ) = D := by exact_mod_cast he
    have ne : ((r i).den:ℚ) ≠ 0 := by exact_mod_cast (r i).den_nz
    calc
      _ = (D:ℚ) * (((r i).num:ℚ)/(r i).den) := by field_simp; linear_combination (r i).num * eQ
      _ = _ := congrArg (fun x : ℚ => D*x) hnum

  have integer_left_inverse {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (A : Matrix J I ℤ) (hinj : Function.Injective (A.map (Int.castRingHom ℚ)).mulVec) :
      ∃ D : ℕ, 0 < D ∧ ∃ B : Matrix I J ℤ,
        ∀ θ : I → ℝ, ∀ i, (∑ j, (B i j:ℝ) * ∑ s, (A j s:ℝ)*θ s) = D*θ i := by
    classical
    let A' := A.map (Int.castRingHom ℚ)
    obtain ⟨g,hg⟩ := A'.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
    let L := LinearMap.toMatrix' g
    have hL : L * A' = 1 := by
      have h := congrArg LinearMap.toMatrix' hg
      simpa only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id] using h
    obtain ⟨D,hD,v,hv⟩ := common_den (fun p : I × J => L p.1 p.2)
    let B : Matrix I J ℤ := Matrix.of (fun i j => v (i,j))
    have ent (i : I) (j : J) : (B i j:ℚ)=D*L i j := hv (i,j)
    have ident (i s : I) : (∑ j, (B i j:ℝ)*(A j s:ℝ)) = if i=s then D else 0 := by
      have e := congrArg (fun M : Matrix I I ℚ => M i s) hL
      change (∑ j, L i j * (A j s:ℚ)) = (1 : Matrix I I ℚ) i s at e
      have z : (∑ j, (B i j:ℚ)*(A j s:ℚ)) = (if i=s then (D:ℚ) else 0) := by
        simp_rw [ent,mul_assoc]
        rw [← mul_sum,e,Matrix.one_apply]
        split_ifs <;> simp
      exact_mod_cast z
    refine ⟨D,hD,B,?_⟩
    intro θ i
    simp_rw [mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← sum_mul,ident]
    simp

  let omegaD (d : ℕ) (t : ℝ) : ℝ :=
    (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
    (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))

  let comparison {n : ℕ} (w : Fin (4+n) → ℤ) (u : Fin (4+n) → ℝ) : ℝ :=
    Real.cos (pairing (tailN w) (tailN u)) *
      omegaD 4 (lengthZ (head4 w)*Real.sqrt (sqR (head4 u)))

  let Design : Prop := ∀ n : ℕ, 0 < n → ∀ W : Finset (Fin (4+n) → ℤ),
      (∀ w ∈ W, head4 w ≠ 0) → ∀ e : ℝ, 0 < e →
      ∃ (h J : ℕ) (R : Fin J → Matrix (Fin (4+n)) (Fin (4+n)) ℤ), 0 < h ∧ 0 < J ∧
      (∀ i, sim h (R i)) ∧
      (∀ S : Finset (Fin J), e*J < S.card →
        Function.Injective (Matrix.of (fun (j : S) i =>
          ((R j.val i (finSumFinEquiv (Sum.inl (0:Fin 4)))):ℚ))).mulVec) ∧
      ∀ u : Fin (4+n) → ℝ, ∀ w ∈ W, |avg (fun i => comparison w (pull (R i) u)) -
        omegaD (4+n) (lengthZ w*((h:ℝ)*Real.sqrt (sqR u)))| ≤ e

  have ortho_sq {I : Type} [Fintype I] [DecidableEq I] (H : Matrix.unitaryGroup I ℝ) (u : I → ℝ) :
      (∑ i, ((H.val *ᵥ u) i)^2) = ∑ i, (u i)^2 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp H.property
    have ht : H.val.transpose*H.val = 1 := by simpa [Matrix.star_eq_conjTranspose] using h
    change (∑ i, ((H.val *ᵥ u) i)^2) = _
    simp only [pow_two]
    change (H.val *ᵥ u) ⬝ᵥ (H.val *ᵥ u) = u ⬝ᵥ u
    rw [← Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec,ht,Matrix.one_mulVec]

  have clear_orthogonal_family {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
      (H : J → Matrix.unitaryGroup I ℝ)
      (rat : ∀ k i j, ∃ q : ℚ, (H k).val i j = (q:ℝ)) :
      ∃ D : ℕ, 0 < D ∧ ∃ B : J → Matrix I I ℤ,
        (∀ k i j, (B k i j:ℝ) = D*(H k).val i j) ∧
        (∀ k (w : I → ℤ), (∑ t, ((B k *ᵥ w) t:ℝ)^2)=(D:ℝ)^2 * ∑ t, (w t:ℝ)^2) ∧
        ∀ k, Function.Injective ((B k).map (Int.castRingHom ℚ)).transpose.mulVec := by
    classical
    choose q hq using rat
    obtain ⟨D,hD,v,hv⟩ := common_den (fun t : J × I × I => q t.1 t.2.1 t.2.2)
    let B (k : J) : Matrix I I ℤ := Matrix.of (fun i j => v (k,i,j))
    have ent (k : J) (i j : I) : (B k i j:ℝ)=D*(H k).val i j := by
      rw [hq]
      exact_mod_cast hv (k,i,j)
    have dpos : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    refine ⟨D,hD,B,ent,?_,?_⟩
    · intro k w
      have e (t : I) : ((B k *ᵥ w) t:ℝ) = D*((H k).val *ᵥ (fun i => (w i:ℝ))) t := by
        simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul,ent,mul_assoc,Finset.mul_sum]
      simp only [e,mul_pow,← Finset.mul_sum,ortho_sq]
    · intro k u u' hu
      have realEq (t : I) : ((H k).val.transpose *ᵥ (fun i => (u i:ℝ))) t =
          ((H k).val.transpose *ᵥ (fun i => (u' i:ℝ))) t := by
        have eq := congrFun hu t
        change ∑ j,(B k j t:ℚ)*u j=∑ j,(B k j t:ℚ)*u' j at eq
        have er : ∑ j,(B k j t:ℝ)*(u j:ℝ)=∑ j,(B k j t:ℝ)*(u' j:ℝ) := by exact_mod_cast eq
        simp only [ent,mul_assoc,← Finset.mul_sum] at er
        exact mul_left_cancel₀ dpos er
      have eq := congrArg ((H k).val.mulVec) (funext realEq)
      have ht : (H k).val * (H k).val.transpose=1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (H k).property
      simp only [Matrix.mulVec_mulVec,ht,Matrix.one_mulVec] at eq
      funext j
      exact_mod_cast congrFun eq j

  have large_fiber {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (S : Finset (I × J)) (b : ℝ) (hb : (Fintype.card I:ℝ)*b < S.card) :
      ∃ i : I, b < ((Finset.univ.filter (fun j => (i,j) ∈ S)).card:ℝ) := by
    classical
    by_contra! no
    have hsum := Finset.sum_le_sum (s:=univ) (fun i _ => no i)
    have eq : (∑ i : I, ((Finset.univ.filter (fun j : J => (i,j) ∈ S)).card:ℝ)) = S.card := by
      calc
        _ = ∑ i : I, ∑ j : J, if (i,j) ∈ S then (1:ℝ) else 0 := by simp
        _ = ∑ p : I × J, if p ∈ S then (1:ℝ) else 0 := (Fintype.sum_prod_type (fun p : I × J => if p ∈ S then (1:ℝ) else 0)).symm
        _ = _ := by simp
    rw [eq] at hsum
    have hh : (S.card:ℝ) ≤ (Fintype.card I:ℝ)*b := by simpa using hsum
    exact hb.not_ge hh

  have product_rank {D I J : Type} [Fintype D] [Fintype I] [Fintype J]
      [DecidableEq I] [DecidableEq J] (j₀ : D) (e : ℝ)
      (A : J → Matrix D D ℤ) (B : I → Matrix D D ℤ)
      (rank : ∀ S : Finset J, e*Fintype.card J < S.card →
        Function.Injective (Matrix.of (fun (j : S) i => (A j.val i j₀:ℚ))).mulVec)
      (inv : ∀ i, Function.Injective ((B i).map (Int.castRingHom ℚ)).transpose.mulVec) :
      ∀ S : Finset (I × J), e*Fintype.card (I × J) < S.card →
        Function.Injective (Matrix.of (fun (j : S) i => ((B j.val.1*A j.val.2) i j₀:ℚ))).mulVec := by
    classical
    intro S hS
    have hi' : (Fintype.card I:ℝ)*(e*Fintype.card J) < S.card := by
      simpa only [Fintype.card_prod,Nat.cast_mul,mul_left_comm] using hS
    obtain ⟨i,hi⟩ := large_fiber S _ hi'
    let U := Finset.univ.filter (fun j => (i,j) ∈ S)
    intro x y hxy
    apply inv i
    apply rank U hi
    funext j
    have hmem : (i,j.val) ∈ S := (Finset.mem_filter.mp j.property).2
    have val (w : D → ℚ) : (∑ t, (A j.val t j₀:ℚ)*((((B i).map (Int.castRingHom ℚ)).transpose *ᵥ w) t)) =
        ∑ t, ((B i*A j.val) t j₀:ℚ)*w t := by
      simp only [Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.map_apply,
        Int.coe_castRingHom,Int.cast_sum,Int.cast_mul,mul_sum,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro z _
      ring
    have h := congrFun hxy ⟨(i,j.val),hmem⟩
    change (∑ t, (A j.val t j₀:ℚ)*_) = (∑ t, (A j.val t j₀:ℚ)*_)
    rw [val x,val y]
    exact h

  have pull_product {I : Type} [Fintype I] (A B : Matrix I I ℤ) (θ : I → ℝ) :
      pull (B*A) θ = pull A (pull B θ) := by
    funext j
    simp only [pull,Matrix.mul_apply,Int.cast_sum,Int.cast_mul,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro t _
    ring

  have pull_scaled_orthogonal {I : Type} [Fintype I] [DecidableEq I] (D : ℕ)
      (B : Matrix I I ℤ) (H : Matrix.unitaryGroup I ℝ)
      (hB : ∀ i j, (B i j:ℝ)=D*H.val i j) (u : I → ℝ) :
      pull B u = H.val.transpose *ᵥ (fun i => (D:ℝ)*u i) := by
    funext j
    simp only [pull,hB,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
    apply sum_congr rfl
    intro i _
    ring

  have ortho_transpose_sq {I : Type} [Fintype I] [DecidableEq I]
      (H : Matrix.unitaryGroup I ℝ) (u : I → ℝ) :
      sqR (H.val.transpose *ᵥ u) = sqR u := by
    exact ortho_sq (⟨_,Matrix.transpose_mem_unitaryGroup_iff.mpr H.property⟩ : Matrix.unitaryGroup I ℝ) u

  have sqR_scale {I : Type} [Fintype I] (r : ℝ) (u : I → ℝ) :
      sqR (fun i => r*u i) = r^2*sqR u := by simp [sqR,mul_pow,Finset.mul_sum]

  have realize_product {d k J : ℕ} [NeZero d] (h k₀ : ℕ) (e : ℝ)
      (A : Fin J → Matrix (Fin d) (Fin d) ℤ) (B : Fin k → Matrix (Fin d) (Fin d) ℤ)
      (hA : ∀ j, sim h (A j)) (hB : ∀ i, sim k₀ (B i))
      (rank : ∀ S : Finset (Fin J), e*J < S.card →
        Function.Injective (Matrix.of (fun (j : S) i => (A j.val i 0:ℚ))).mulVec)
      (hinv : ∀ i, Function.Injective ((B i).map (Int.castRingHom ℚ)).transpose.mulVec) :
      ∃ R : Fin (k*J) → Matrix (Fin d) (Fin d) ℤ, (∀ t, sim (k₀*h) (R t)) ∧
        (∀ S : Finset (Fin (k*J)), e*(k*J:ℕ) < S.card →
          Function.Injective (Matrix.of (fun (j : S) i => (R j.val i 0:ℚ))).mulVec) ∧
        ∀ f : Matrix (Fin d) (Fin d) ℤ → ℝ, avg (fun t => f (R t)) =
          avg (fun i => avg (fun j => f (B i*A j))) := by
    classical
    let E : Fin k × Fin J ≃ Fin (k*J) := finProdFinEquiv
    let R (t : Fin (k*J)) := B (E.symm t).1 * A (E.symm t).2
    refine ⟨R,fun t => sim_comp (hB _) (hA _),?_,?_⟩
    · intro S hS
      let U := S.map E.symm.toEmbedding
      have hcard : U.card=S.card := Finset.card_map _
      have h := product_rank (0:Fin d) e A B (by simpa using rank) hinv U
        (by simpa only [Fintype.card_prod,Fintype.card_fin,hcard] using hS)
      intro w w' hww'
      apply h
      funext j
      obtain ⟨t,ht,htj⟩ := Finset.mem_map.mp j.property
      have val := congrFun hww' ⟨t,ht⟩
      change (∑ i, ((B j.val.1*A j.val.2) i 0:ℚ)*w i) =
        ∑ i, ((B j.val.1*A j.val.2) i 0:ℚ)*w' i
      change E.symm t=j.val at htj
      rw [← htj]
      exact val
    · intro f
      rw [← avg_prod (fun t : Fin k × Fin J => f (B t.1*A t.2))]
      simp only [avg,Fintype.card_fin,Fintype.card_prod]
      rw [E.symm.sum_comp (fun t : Fin k × Fin J => f (B t.1*A t.2))]

  have reflection_projections_separate {d : ℕ} [NeZero d] (hd : 2 ≤ d)
      {ι : Type} [Fintype ι] (t : ι → ℚ) (ht : Function.Injective t)
      (hcard : 2 * (d-1) < Fintype.card ι) (w : Fin d → ℚ)
      (hz : ∀ j, w 0 * (∑ i : Fin d, (t j)^(2*i.val)) -
        2 * ∑ i : Fin d, w i * (t j)^i.val = 0) : w = 0 := by
    classical
    let A : ℚ[X] := ∑ i : Fin d, monomial (2*i.val) (w 0)
    let B : ℚ[X] := ∑ i : Fin d, monomial i.val (2*w i)
    have degA : A.natDegree ≤ 2*(d-1) :=
      natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (by have := i.isLt; omega)
    have degB : B.natDegree ≤ d-1 :=
      natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (by have := i.isLt; omega)
    have hAB : A = B := by
      apply sub_eq_zero.mp
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ ht ?_ ?_
      · intro j
        simp only [eval_sub, A, B, eval_finsetSum, eval_monomial, Finset.mul_sum, mul_assoc] at hz ⊢
        simpa [Finset.mul_sum, mul_assoc] using hz j
      · exact lt_of_le_of_lt ((natDegree_sub_le A B).trans (max_le degA (by omega))) hcard
    let last : Fin d := ⟨d-1, by omega⟩
    have acoeff : A.coeff (2*(d-1)) = w 0 := by
      rw [show A = _ from rfl, finsetSum_coeff]
      rw [Finset.sum_eq_single last]
      · simp [last]
      · intro i _ hi
        exact coeff_monomial_of_ne _ (by have : i.val ≠ last.val := fun h => hi (Fin.ext h)
                                         dsimp [last] at this; omega)
      · simp
    have wzero : w 0 = 0 := by
      rw [hAB, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt degB (by omega))] at acoeff
      exact acoeff.symm
    have hB : B = 0 := by rw [← hAB]; simp [A,wzero]
    funext j
    have cj := congrArg (fun p : ℚ[X] => p.coeff j.val) hB
    change B.coeff j.val = (0:ℚ[X]).coeff j.val at cj
    have cB : B.coeff j.val = 2 * w j := by
      rw [show B = _ from rfl, finsetSum_coeff, Finset.sum_eq_single j]
      · simp
      · intro i _ hne
        exact coeff_monomial_of_ne _ (fun h => hne (Fin.ext h.symm))
      · simp
    rw [cB, coeff_zero] at cj
    change w j = 0
    linarith

  have householder_norm {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
      (u w : ι → R) :
      let D := ∑ i, (u i)^2
      let A : Matrix ι ι R := fun i j => (if i=j then D else 0) - 2*u i*u j
      ∑ i, ((A *ᵥ w) i)^2 = D^2 * ∑ i, (w i)^2 := by
    classical
    dsimp only
    let D := ∑ i, (u i)^2
    let S := ∑ i, u i * w i
    have hrow (i : ι) :
        (∑ j, ((if i=j then D else 0) - 2*u i*u j)*w j) = D*w i - (2*u i)*S := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      simp [S, Finset.mul_sum, ite_mul, mul_assoc]
    change ∑ i, (∑ j, ((if i=j then D else 0)-2*u i*u j)*w j)^2 = _
    simp_rw [hrow]
    calc
      _ = ∑ i, (D^2*(w i)^2 - (4*D*S) * (u i*w i) + (4*S^2) * (u i)^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum]
        change D^2 * _ - (4*D*S)*S + (4*S^2)*D = D^2 * _
        ring

  have common_scale_reflections {d : ℕ} [NeZero d] (hd : 2 ≤ d)
      {ι : Type} [Fintype ι] (t : ι → ℤ) (ht : Function.Injective t) :
      ∃ L : ℕ, 0 < L ∧ ∃ A : ι → Matrix (Fin d) (Fin d) ℤ,
        (∀ s (w : Fin d → ℤ), ∑ i, ((A s *ᵥ w) i)^2 = (L:ℤ)^2 * ∑ i, (w i)^2) ∧
        ∀ S : Finset ι, 2*(d-1) < S.card →
          Function.Injective ((Matrix.of fun (s : S) (i : Fin d) => (A s.val i 0:ℚ)).mulVec) := by
    classical
    let u (s : ι) (i : Fin d) := (t s)^i.val
    let D (s : ι) := ∑ i, (u s i)^2
    have hD (s : ι) : 0 < D s := by
      apply Finset.sum_pos' (fun i _ => sq_nonneg _)
      exact ⟨0,mem_univ _,by simp [u]⟩
    let c (s : ι) := ∏ j ∈ Finset.univ.erase s, D j
    have hc (s : ι) : 0 < c s := Finset.prod_pos fun j _ => hD j
    let Z := ∏ s, D s
    have hZ : 0 < Z := Finset.prod_pos fun s _ => hD s
    have hcD (s : ι) : c s * D s = Z := Finset.prod_erase_mul _ _ (mem_univ s)
    let A (s : ι) : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j =>
      c s * ((if i = j then D s else 0) - 2*u s i*u s j)
    have hscale : (Z.toNat : ℤ) = Z := Int.toNat_of_nonneg hZ.le
    refine ⟨Z.toNat, by omega, A, ?_, ?_⟩
    · intro s w
      have hh := householder_norm (u s) w
      let A' : Matrix (Fin d) (Fin d) ℤ := fun i j => (if i=j then D s else 0) - 2*u s i*u s j
      change ∑ i, ((A' *ᵥ w) i)^2 = (D s)^2 * ∑ i, (w i)^2 at hh
      have hrow (i : Fin d) : (A s *ᵥ w) i = c s * ((A' *ᵥ w) i) := by
        simp only [A,A',Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.mul_sum,mul_assoc]
      simp only [hrow,mul_pow]
      rw [← Finset.mul_sum, hh, hscale, ← mul_assoc, ← mul_pow, hcD]
    · intro S hS
      let M : Matrix S (Fin d) ℚ := Matrix.of fun s i => (A s.val i 0:ℚ)
      change Function.Injective M.mulVec
      change Function.Injective M.toLin'
      apply LinearMap.ker_eq_bot.mp
      rw [LinearMap.ker_eq_bot']
      intro w hw
      refine reflection_projections_separate hd (fun s : S => (t s.val:ℚ)) ?_ (by simpa using hS) w ?_
      · intro a b hab
        change (t a.val:ℚ) = t b.val at hab
        exact Subtype.ext (ht (by exact_mod_cast hab))
      · intro j
        have e := congrFun hw j
        change (∑ i, (A j.val i 0:ℚ) * w i) = 0 at e
        have hcq : (c j.val:ℚ) ≠ 0 := by exact_mod_cast (hc j.val).ne'
        have hr (i : Fin d) : (A j.val i 0:ℚ) =
            (c j.val:ℚ) * ((if i=0 then (D j.val:ℚ) else 0) - 2*(t j.val:ℚ)^i.val) := by
          by_cases he : i=0 <;> simp [A,u,he]
        simp_rw [hr,mul_assoc] at e
        rw [← Finset.mul_sum] at e
        have e' := (mul_eq_zero.mp e).resolve_left hcq
        have hDq : (D j.val:ℚ) = ∑ i : Fin d, (t j.val:ℚ)^(2*i.val) := by
          simp only [D,u,Int.cast_sum,Int.cast_pow]
          apply Finset.sum_congr rfl
          intro i _
          rw [← pow_mul, Nat.mul_comm]
        simp only [sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
          Finset.mem_univ, if_true] at e'
        rw [← hDq, mul_comm (w 0)]
        convert e' using 2
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring

  have rank_energy {I J : Type} [Fintype I] [Fintype J]
      [DecidableEq I] [DecidableEq J] (A : Matrix J I ℤ)
      (hinj : Function.Injective (A.map (Int.castRingHom ℚ)).mulVec) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : I → ℝ) (δ : ℝ), 0 ≤ δ →
        (∀ j, (∑ i, (A j i:ℝ)*u i)^2 ≤ δ) → sqR u ≤ C*δ := by
    classical
    obtain ⟨D,hD,B,hB⟩ := integer_left_inverse A hinj
    let N := ∑ i, ∑ j, (B i j:ℝ)^2
    have hN : 0 ≤ N := by dsimp [N]; positivity
    refine ⟨N * (Fintype.card J : ℝ), by positivity, ?_⟩
    intro u δ _ hδ
    let y (j : J) := ∑ i, (A j i:ℝ)*u i
    have hy : ∑ j, y j ^ 2 ≤ (Fintype.card J:ℝ)*δ := by
      simpa using Finset.sum_le_sum (s:=univ) (fun j _ => hδ j)
    have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
    have one (i : I) : (u i)^2 ≤ (∑ j, (B i j:ℝ)^2)*((Fintype.card J:ℝ)*δ) := by
      have cs := sum_mul_sq_le_sq_mul_sq univ (fun j => (B i j:ℝ)) y
      change (∑ j, (B i j:ℝ)*∑ i, (A j i:ℝ)*u i)^2 ≤ _ at cs
      rw [hB,mul_pow] at cs
      calc
        (u i)^2 ≤ (D:ℝ)^2 * (u i)^2 := by
          exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
        _ ≤ _ := cs
        _ ≤ _ := mul_le_mul_of_nonneg_left hy (by positivity)
    simpa [sqR,N,← Finset.sum_mul,mul_assoc] using Finset.sum_le_sum (s:=univ) (fun i _ => one i)

  have rank_projection_sparse {I J : Type} [Fintype I] [Fintype J]
      [DecidableEq I] [DecidableEq J] (A : Matrix J I ℤ) (b : ℝ)
      (rank : ∀ S : Finset J, b < S.card →
        Function.Injective (Matrix.of (fun (j : S) i => (A j.val i:ℚ))).mulVec) :
      ∃ κ : ℝ, 0 < κ ∧ ∀ u : I → ℝ, 0 < sqR u →
        ((univ.filter (fun j => (∑ i, (A j i:ℝ)*u i)^2 ≤ κ*sqR u)).card:ℝ) ≤ b := by
    classical
    let K := {S : Finset J // b < S.card}
    have get (k : K) := rank_energy (Matrix.of (fun (j : k.val) i => A j.val i))
      (rank k.val k.property)
    choose C hC hc using get
    let M := 1+∑ k,C k
    have hM : 0 < M := by
      dsimp [M]
      linarith [sum_nonneg (s:=univ) (fun k _ => hC k)]
    refine ⟨M⁻¹,inv_pos.mpr hM,?_⟩
    intro u hu
    let S := univ.filter (fun j => (∑ i, (A j i:ℝ)*u i)^2 ≤ M⁻¹*sqR u)
    change (S.card:ℝ) ≤ b
    by_contra! big
    let k : K := ⟨S,big⟩
    have small (j : k.val) : (∑ i, (A j.val i:ℝ)*u i)^2 ≤ M⁻¹*sqR u :=
      (mem_filter.mp j.property).2
    have lower := hc k u (M⁻¹*sqR u) (by positivity) small
    have less : C k < M := by
      have := single_le_sum (s:=univ) (f:=C) (fun l _ => hC l) (mem_univ k)
      dsimp [M]
      linarith
    have coef : C k * M⁻¹ < 1 := by rwa [← div_eq_mul_inv,div_lt_one hM]
    linarith only [mul_lt_mul_of_pos_right coef hu, show sqR u ≤ (C k * M⁻¹)*sqR u by simpa [mul_assoc] using lower]

  have omegaD_abs_le_one (d : ℕ) (hd : 3 ≤ d) (t : ℝ) : |omegaD d t| ≤ 1 := by
    let a := ((d:ℝ)-3)/2
    let w (u:ℝ) := (1-u^2)^a
    have ha : 0 ≤ a := by
      dsimp [a]
      have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have wc : Continuous w := (Real.continuous_rpow_const ha).comp (show Continuous (fun u:ℝ => 1-u^2) by fun_prop)
    have cc : Continuous (fun u => Real.cos (2*Real.pi*t*u)*w u) := by fun_prop
    have hmass : 0 < ∫ u in (-1:ℝ)..1,w u := by
      apply intervalIntegral.intervalIntegral_pos_of_pos_on (wc.intervalIntegrable _ _)
      · intro u hu
        apply Real.rpow_pos_of_pos
        nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0 < u+1 by linarith [hu.1])]
      · norm_num
    have non (u : ℝ) (hu : u ∈ Set.Icc (-1:ℝ) 1) : 0 ≤ w u := by
      apply Real.rpow_nonneg
      nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ u+1 by linarith [hu.1])]
    change |(∫ u in (-1:ℝ)..1, Real.cos (2*Real.pi*t*u)*w u)/(∫ u in (-1:ℝ)..1,w u)| ≤ 1
    rw [abs_div,abs_of_pos hmass,div_le_one hmass,abs_le]
    constructor
    · rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_mono_on (by norm_num) (wc.neg.intervalIntegrable _ _) (cc.intervalIntegrable _ _)
      intro u hu
      change -w u ≤ _
      nlinarith only [mul_le_mul_of_nonneg_right (Real.neg_one_le_cos (2*Real.pi*t*u)) (non u hu)]
    · apply intervalIntegral.integral_mono_on (by norm_num) (cc.intervalIntegrable _ _) (wc.intervalIntegrable _ _)
      intro u hu
      exact mul_le_of_le_one_left (non u hu) (Real.cos_le_one _)

  have omegaD_uniform_tail {ι : Type} (d : ℕ) (hd : 3 ≤ d) (W : Finset ι)
      (L : ι → ℝ) (hL : ∀ w ∈ W, 0 < L w) (e : ℝ) (he : 0 < e) :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ t, D ≤ t → ∀ w ∈ W, |omegaD d (L w*t)| ≤ e := by
    have ha : 0 ≤ ((d:ℝ)-3)/2 := by
      have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hc := (Real.continuous_rpow_const ha).comp (show Continuous (fun u : ℝ => 1-u^2) by fun_prop)
    have ht : Tendsto (omegaD d) atTop (𝓝 0) := by
      dsimp only [omegaD]
      simpa using (OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.decay _ hc).div_const
        (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
    have each (w : ι) (hw : w ∈ W) : ∀ᶠ t : ℝ in atTop, |omegaD d (L w*t)| ≤ e := by
      have h := (ht.comp (tendsto_id.const_mul_atTop (hL w hw))).norm
      simpa [Function.comp_def,Real.norm_eq_abs] using h.eventually_le_const (by simpa using he : ‖(0:ℝ)‖ < e)
    obtain ⟨D,hD⟩ := Filter.eventually_atTop.1 ((Finset.eventually_all W).mpr each)
    exact ⟨max 0 D,le_max_left _ _, fun t ht => hD t ((le_max_right _ _).trans ht)⟩

  have design_comparison_tail {n J : ℕ} (hJ : 0 < J)
      (R : Fin J → Matrix (Fin (4+n)) (Fin (4+n)) ℤ)
      (W : Finset (Fin (4+n) → ℤ)) (hW : ∀ w ∈ W, head4 w ≠ 0)
      (e : ℝ) (he : 0 < e)
      (rank : ∀ S : Finset (Fin J), e*J < S.card →
        Function.Injective (Matrix.of (fun (j : S) i =>
          ((R j.val i (finSumFinEquiv (Sum.inl (0:Fin 4)))):ℚ))).mulVec) :
      ∃ T : ℝ, 0 < T ∧ ∀ u : Fin (4+n) → ℝ, T ≤ sqR u → ∀ w ∈ W,
        |avg (fun j => comparison w (pull (R j) u))| ≤ 2*e := by
    classical
    let A := Matrix.of (fun (j:Fin J) i => R j i (finSumFinEquiv (Sum.inl (0:Fin 4))))
    obtain ⟨κ,hκ,hsparse⟩ := rank_projection_sparse A (e*J) rank
    have hL (w : Fin (4+n) → ℤ) (hw : w ∈ W) : 0 < lengthZ (head4 w) := by
      apply Real.sqrt_pos.mpr
      apply Finset.sum_pos'
      · exact fun i _ => sq_nonneg _
      · obtain ⟨i,hi⟩ := Function.ne_iff.mp (hW w hw)
        exact ⟨i,mem_univ _,sq_pos_of_ne_zero (by change ((head4 w i : ℤ):ℝ) ≠ 0; exact_mod_cast (show head4 w i ≠ 0 from hi))⟩
    obtain ⟨D,hD,far⟩ := omegaD_uniform_tail 4 (by decide) W (fun w => lengthZ (head4 w)) hL e he
    refine ⟨D^2/κ+1,by positivity,?_⟩
    intro u hu w hw
    let B := univ.filter (fun j => (∑ i, (A j i:ℝ)*u i)^2 ≤ κ*sqR u)
    have hq : 0 < sqR u := lt_of_lt_of_le (by positivity) hu
    have hb : (B.card:ℝ) ≤ e*J := hsparse u hq
    have : Nonempty (Fin J) := ⟨⟨0,hJ⟩⟩
    apply sparse_avg B e he.le _ _ _ (by simpa using hb)
    · intro j
      dsimp only [comparison]
      rw [abs_mul]
      exact mul_le_one₀ (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩) (abs_nonneg _)
        (omegaD_abs_le_one 4 (by decide) _)
    · intro j hj
      have hp : κ*sqR u < (∑ i, (A j i:ℝ)*u i)^2 := by
        simpa only [B,mem_filter,Finset.mem_univ,true_and,not_le] using hj
      have hfirst : (∑ i, (A j i:ℝ)*u i)^2 ≤ sqR (head4 (pull (R j) u)) := by
        exact single_le_sum (s:=univ) (f:=fun r:Fin 4 => (head4 (pull (R j) u) r)^2)
          (fun r _ => sq_nonneg _) (mem_univ 0)
      have hrad : D ≤ Real.sqrt (sqR (head4 (pull (R j) u))) := by
        apply Real.le_sqrt_of_sq_le
        have h1 : D^2/κ ≤ sqR u := by linarith
        have h2 := (div_le_iff₀ hκ).mp h1
        linarith
      dsimp only [comparison]
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)).trans
        (far _ hrad w hw)

  let BoundedAngular : Prop := ∀ n : ℕ, 0 < n → ∀ L J : ℕ, 0 < L → 0 < J →
      ∀ A : Fin J → Matrix (Fin (4+n)) (Fin (4+n)) ℤ, (∀ l, sim L (A l)) →
      ∀ W : Finset (Fin (4+n) → ℤ), ∀ T e : ℝ, 0 < T → 0 < e →
      ∃ (k : ℕ) (H : Fin k → Matrix.unitaryGroup (Fin (4+n)) ℝ), 0 < k ∧
        (∀ i s t, ∃ q : ℚ, (H i).val s t=(q:ℝ)) ∧
        ∀ u : Fin (4+n) → ℝ, sqR u ≤ T → ∀ w ∈ W,
          |avg (fun i => avg (fun l => comparison w (pull (A l) ((H i).val.transpose *ᵥ u)))) -
           omegaD (4+n) (lengthZ w*(L*Real.sqrt (sqR u)))| ≤ e

  have design_of_bounded (bounded : BoundedAngular) : Design := by
    classical
    intro n hn W hw ε hε
    let e := ε/4
    have he : 0 < e := by dsimp [e]; positivity
    obtain ⟨J,hJ⟩ := exists_nat_gt ((2*(4+n-1):ℕ)/e)
    have nump : (0:ℝ) < ((2*(4+n-1):ℕ):ℝ) := by exact_mod_cast (show 0 < 2*(4+n-1) by omega)
    have jR : 0 < (J:ℝ) := (div_pos nump he).trans hJ
    have Jpos : 0 < J := by exact_mod_cast jR
    have : NeZero J := ⟨Jpos.ne'⟩
    obtain ⟨L,hL,A,hsim,hrank⟩ := common_scale_reflections (d:=4+n) (by omega)
      (fun i : Fin J => (i.val:ℤ)) (fun i j h => Fin.ext (by change (i.val:ℤ) = (j.val:ℤ) at h; exact_mod_cast h))
    have hsim' (l : Fin J) : sim L (A l) := fun w => by exact_mod_cast hsim l w
    have rank (S : Finset (Fin J)) (hs : e*J < S.card) :
        Function.Injective (Matrix.of (fun (j : S) i =>
          ((A j.val i (0:Fin (4+n))):ℚ))).mulVec := by
      apply hrank
      have lo := (div_lt_iff₀ he).mp hJ
      exact_mod_cast (show ((2*(4+n-1):ℕ):ℝ)<S.card by linarith)
    have f0 : finSumFinEquiv (Sum.inl (0:Fin 4)) = (0:Fin (4+n)) := Fin.ext rfl
    obtain ⟨T₀,hT₀,tail⟩ := design_comparison_tail Jpos A W hw e he (by simpa only [f0] using rank)
    have wpos (w : Fin (4+n) → ℤ) (h : w ∈ W) : 0 < lengthZ w := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (hw w h)
      apply Real.sqrt_pos.mpr
      apply Finset.sum_pos' (fun i _ => sq_nonneg _)
      refine ⟨finSumFinEquiv (Sum.inl i),mem_univ _,sq_pos_of_ne_zero ?_⟩
      change (w (finSumFinEquiv (Sum.inl i)):ℝ) ≠ 0
      exact_mod_cast (show w (finSumFinEquiv (Sum.inl i))≠0 from hi)
    obtain ⟨D,hD,decay⟩ := omegaD_uniform_tail (4+n) (by omega) W lengthZ wpos e he
    let T := max T₀ (D^2)
    have hTp : 0 < T := hT₀.trans_le (le_max_left _ _)
    obtain ⟨k,H,hk,hRat,compact⟩ := bounded n hn L J hL Jpos A hsim' W T e hTp he
    have : NeZero k := ⟨hk.ne'⟩
    obtain ⟨M,hM,B,hEnt,hB,hinv⟩ := clear_orthogonal_family H hRat
    obtain ⟨R,hnorm,hrank',heq⟩ := realize_product L M e A B hsim' hB rank hinv
    refine ⟨M*L,k*J,R,Nat.mul_pos hM hL,Nat.mul_pos hk Jpos,hnorm,?_,?_⟩
    · intro S hS
      rw [f0]
      apply hrank'
      have hp : 0 ≤ ((k*J:ℕ):ℝ) := by positivity
      have eε : e ≤ ε := by dsimp [e]; linarith
      exact (mul_le_mul_of_nonneg_right eε hp).trans_lt hS
    intro u w hmem
    let v (s : Fin (4+n)) := (M:ℝ)*u s
    have pullB (i : Fin k) : pull (B i) u = (H i).val.transpose *ᵥ v :=
      pull_scaled_orthogonal M _ _ (hEnt i) u
    have rad : (M*L:ℕ)*Real.sqrt (sqR u) = (L:ℝ)*Real.sqrt (sqR v) := by
      change ((M*L:ℕ):ℝ)*_ = (L:ℝ)*Real.sqrt (sqR (fun s => (M:ℝ)*u s))
      rw [sqR_scale,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]
      push_cast
      ring
    rw [heq (fun C => comparison w (pull C u)),rad]
    simp only [pull_product,pullB]
    by_cases hbound : sqR v ≤ T
    · have h := compact v hbound w hmem
      exact h.trans (by dsimp [e]; linarith)
    · have hlarge : T ≤ sqR v := le_of_not_ge hbound
      have hq : T₀ ≤ sqR v := (le_max_left _ _).trans hlarge
      have absavg := avg_abs_le (fun i : Fin k => avg (fun l => comparison w (pull (A l) ((H i).val.transpose *ᵥ v)))) (2*e)
        (fun i => tail _ (by rwa [ortho_transpose_sq]) w hmem)
      have hdsq : D^2 ≤ sqR v := (le_max_right _ _).trans hlarge
      have hroot : D ≤ Real.sqrt (sqR v) := Real.le_sqrt_of_sq_le hdsq
      have hLR : (1:ℝ) ≤ L := by exact_mod_cast hL
      have htime := hroot.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hLR)
      have hdecay := decay _ htime w hmem
      refine (abs_sub _ _).trans ?_
      dsimp only [e] at absavg hdecay
      linarith only [absavg,hdecay,hε]
  exact design_of_bounded integralEstimate
end

open Finset Matrix MeasureTheory Set Filter
open scoped Classical Topology

end Davies704ShellR2.Design

open Finset Matrix

namespace OMA.DaviesDirectRotation

def H1 : Prop :=
  let pairing {I : Type} [Fintype I] (w : I → ℤ) (θ : I → ℝ) : ℝ :=
    2*Real.pi*∑ i, (w i:ℝ)*θ i
  let phase {I : Type} [Fintype I] (w : I → ℤ) (θ : I → ℝ) : ℝ :=
    Real.cos (pairing w θ)
  let avg {I : Type} [Fintype I] (f : I → ℝ) : ℝ :=
    (1/(Fintype.card I:ℝ))*∑ i, f i
  let sqR {I : Type} [Fintype I] (u : I → ℝ) : ℝ := ∑ i, (u i)^2
  let QInt := Quaternion ℤ
  let coordsEquiv := Quaternion.equivProd ℤ
  let quatShell (N : ℕ) : Finset QInt :=
    let I := Finset.Icc (-(N:ℤ)) (N:ℤ)
    ((I ×ˢ (I ×ˢ (I ×ˢ I))).map coordsEquiv.symm.toEmbedding).filter (fun q => Quaternion.normSq q=N)
  let fourCoordinates (q : Quaternion ℤ) : Fin 4 → ℤ := ![q.re,q.imI,q.imJ,q.imK]
  let FourSquareShell (p : ℕ) := ↥(quatShell (p^2))
  let scalarShellAverage (p : ℕ) (θ : Fin 4 → ℝ) : ℝ :=
    avg (fun z : FourSquareShell p => phase (fourCoordinates z.val) θ)
  ∀ (e : ℝ), 0 < e → ∃ (q : ℕ) (C : ℝ), 0 < q ∧ 0 < C ∧
      ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → 2 < p → ∀ θ : Fin 4 → ℝ,
      (∀ z : Fin 4 → ℤ, (C/p)^2 ≤ sqR (fun i => θ i-(z i:ℝ)/q)) → |scalarShellAverage p θ| ≤ e

/-- Equal-weight rational quadrature for the genuine four-dimensional cosine average,
with one family uniform in both the frequency vector and the unit direction. -/
def H2 : Prop :=
  let sq (u : Fin 4 → ℝ) := ∑ j, (u j)^2
  let omega4 (r : ℝ) :=
    (∫ x in (-1:ℝ)..1, Real.cos (2*Real.pi*r*x)*(1-x^2)^(((4:ℝ)-3)/2)) /
    (∫ x in (-1:ℝ)..1, (1-x^2)^(((4:ℝ)-3)/2))
  ∀ T e : ℝ, 0 < T → 0 < e → ∃ n : ℕ, 0 < n ∧
    ∃ O : Fin n → Matrix.unitaryGroup (Fin 4) ℝ,
      (∀ i k j, ∃ q : ℚ, (O i).val k j = (q:ℝ)) ∧
      ∀ u v : Fin 4 → ℝ, sq u ≤ T → sq v = 1 →
        |(n:ℝ)⁻¹ * ∑ i, Real.cos (2*Real.pi*(∑ k, u k * ((O i).val *ᵥ v) k)) -
          omega4 (Real.sqrt (sq u))| ≤ e

end OMA.DaviesDirectRotation

namespace OMA.DaviesDirectRotation

open Finset Matrix MeasureTheory Set Filter
open scoped Classical Topology

set_option maxRecDepth 8000 in
set_option maxHeartbeats 24000000 in
theorem main : H1 → H2 → OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.H2 := by
  classical
  intro minor cubature
  let Vec4 := Fin 4 → ℝ

  let ZVec4 := Fin 4 → ℤ

  let sqVec (u : Vec4) : ℝ := ∑ i, (u i)^2

  let omega4 (r : ℝ) : ℝ :=
    (∫ x in (-1:ℝ)..1, Real.cos (2*Real.pi*r*x) * (1-x^2)^(((4:ℝ)-3)/2)) /
    (∫ x in (-1:ℝ)..1, (1-x^2)^(((4:ℝ)-3)/2))

  let phase4 (v : ZVec4) (θ : Vec4) : ℝ :=
    Real.cos (2*Real.pi*∑ j, (v j:ℝ)*θ j)

  let shellMean {I : Type} [Fintype I] (v : I → ZVec4) (θ : Vec4) : ℝ :=
    (1/(Fintype.card I:ℝ))*∑ i, phase4 (v i) θ

  let integerSphere {I : Type} (r : ℕ) (v : I → ZVec4) : Prop :=
    ∀ i, ∑ j, (v i j)^2 = (r:ℤ)^2

  let gridFar (q : ℕ) (C : ℝ) (r : ℕ) (θ : Vec4) : Prop :=
    ∀ z : ZVec4, (C/(r:ℝ))^2 ≤ sqVec (fun i => θ i - (z i:ℝ)/q)

  let MinorShell : Prop := ∀ e : ℝ, 0 < e →
    ∃ (q : ℕ) (C : ℝ), 0 < q ∧ 0 < C ∧ ∀ M : ℝ,
      ∃ (r N : ℕ) (x : Fin N → ZVec4),
        M < r ∧ 0 < r ∧ 0 < N ∧ integerSphere r x ∧
        ∀ θ, gridFar q C r θ → |shellMean x θ| ≤ e

  let SmoothShell : Prop := ∀ e : ℝ, 0 < e →
    ∃ (q : ℕ) (C : ℝ), 0 < q ∧ 0 < C ∧ ∀ T M : ℝ,
      ∃ (r N : ℕ) (x : Fin N → ZVec4),
        M < r ∧ 0 < r ∧ 0 < N ∧ integerSphere r x ∧
        (∀ u : Vec4, sqVec u ≤ T →
          |shellMean x (fun k => u k/(r:ℝ)) - omega4 (Real.sqrt (sqVec u))| ≤ e) ∧
        ∀ θ, gridFar q C r θ → |shellMean x θ| ≤ e

  have engine_from_smooth (hs : SmoothShell) :
      OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.H2 := by
    classical
    have hdesign := Davies704ShellR2.Design.finite_design_of_bounded Davies704ShellR2.Design.bounded_angular
    let quatLeft (x : Fin 4 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
      !![x 0, -x 1, -x 2, -x 3;
         x 1, x 0, -x 3, x 2;
         x 2, x 3, x 0, -x 1;
         x 3, -x 2, x 1, x 0]

    have quat_sim (x w : Fin 4 → ℤ) :
        (∑ i, ((quatLeft x *ᵥ w) i)^2) = (∑ i, (x i)^2)*(∑ i, (w i)^2) := by
      simp [quatLeft,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
      ring

    let quatBlock (n p : ℕ) (x : Fin 4 → ℤ) : Matrix (Fin 4 ⊕ Fin n) (Fin 4 ⊕ Fin n) ℤ :=
      Matrix.fromBlocks (quatLeft x) 0 0 (Matrix.diagonal (fun _ => (p:ℤ)))

    let quatMatrix (n p : ℕ) (x : Fin 4 → ℤ) : Matrix (Fin (4+n)) (Fin (4+n)) ℤ :=
      (quatBlock n p x).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

    have block_sim (n p : ℕ) (x : Fin 4 → ℤ)
        (hn : (∑ i, (x i)^2)=(p:ℤ)^2) (w : Fin 4 ⊕ Fin n → ℤ) :
        (∑ i, ((quatBlock n p x *ᵥ w) i)^2) = (p:ℤ)^2*(∑ i, (w i)^2) := by
      dsimp only [quatBlock]
      rw [Matrix.fromBlocks_mulVec]
      simp only [zero_mulVec,add_zero,zero_add,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
        Matrix.mulVec_diagonal,mul_pow,← Finset.mul_sum,quat_sim,hn,mul_add]
      rfl

    have quatMatrix_sim (n p : ℕ) (x : Fin 4 → ℤ)
        (hn : (∑ i, (x i)^2)=(p:ℤ)^2) (w : Fin (4+n) → ℤ) :
        (∑ i, (((quatMatrix n p x *ᵥ w) i:ℤ):ℝ)^2) =
          (p:ℝ)^2*(∑ i, (w i:ℝ)^2) := by
      suffices h : (∑ i, ((quatMatrix n p x *ᵥ w) i)^2) = (p:ℤ)^2*(∑ i, (w i)^2) by
        exact_mod_cast h
      dsimp only [quatMatrix]
      rw [Matrix.submatrix_mulVec_equiv]
      have a := block_sim n p x hn (w ∘ finSumFinEquiv)
      calc
        _ = ∑ i, ((quatBlock n p x *ᵥ (w ∘ finSumFinEquiv)) i)^2 :=
          finSumFinEquiv.symm.sum_comp _
        _ = _ := a.trans (congrArg (fun z : ℤ => (p:ℤ)^2*z) (finSumFinEquiv.sum_comp (fun i => (w i)^2)))

    have phase_transpose {ι : Type} [Fintype ι] (A : Matrix ι ι ℤ)
        (w : ι → ℤ) (θ : ι → ℝ) :
        ∑ i, ((A *ᵥ w) i:ℝ)*θ i = ∑ j, (w j:ℝ)*(∑ i, (A i j:ℝ)*θ i) := by
      simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      ring

    let head4 {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin 4) : R :=
      v (finSumFinEquiv (Sum.inl i))

    let tailN {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin n) : R :=
      v (finSumFinEquiv (Sum.inr i))

    let pairing {I : Type} [Fintype I] (w : I → ℤ) (θ : I → ℝ) : ℝ :=
      2*Real.pi*∑ i, (w i:ℝ)*θ i

    let phase {I : Type} [Fintype I] (w : I → ℤ) (θ : I → ℝ) : ℝ :=
      Real.cos (pairing w θ)

    have quat_pairing (n p : ℕ) (x : Fin 4 → ℤ) (w : Fin (4+n) → ℤ) (θ : Fin (4+n) → ℝ) :
        pairing (quatMatrix n p x *ᵥ w) θ =
          pairing (quatLeft x *ᵥ head4 w) (head4 θ) + p*pairing (tailN w) (tailN θ) := by
      dsimp only [pairing]
      dsimp only [quatMatrix]
      rw [Matrix.submatrix_mulVec_equiv]
      simp only [Equiv.symm_symm,Function.comp_apply]
      rw [← finSumFinEquiv.sum_comp (fun i : Fin (4+n) =>
        (((quatBlock n p x *ᵥ (w ∘ finSumFinEquiv)) (finSumFinEquiv.symm i)):ℝ)*θ i)]
      simp only [Equiv.symm_apply_apply,Fintype.sum_sum_type,quatBlock,Matrix.fromBlocks_mulVec,
        zero_mulVec,add_zero,zero_add,Sum.elim_inl,Sum.elim_inr,Matrix.mulVec_diagonal,
        Int.cast_mul,Int.cast_natCast,Function.comp_apply,head4,tailN]
      change _ = 2 * Real.pi * (∑ i, ((quatLeft x *ᵥ ((w ∘ finSumFinEquiv) ∘ Sum.inl)) i:ℝ) * θ (finSumFinEquiv (Sum.inl i))) + _
      simp_rw [mul_assoc (p:ℝ),← mul_sum]
      ring

    have quatLeft_neg (x : Fin 4 → ℤ) : quatLeft (-x) = -quatLeft x := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [quatLeft]

    have pairing_neg {I : Type} [Fintype I] (w : I → ℤ) (θ : I → ℝ) :
        pairing (-w) θ = -pairing w θ := by simp [pairing]

    have quat_cos_pair (n p : ℕ) (x : Fin 4 → ℤ) (w : Fin (4+n) → ℤ) (θ : Fin (4+n) → ℝ) :
        phase (quatMatrix n p x *ᵥ w) θ + phase (quatMatrix n p (-x) *ᵥ w) θ =
        2 * phase (quatLeft x *ᵥ head4 w) (head4 θ) *
          Real.cos (p*pairing (tailN w) (tailN θ)) := by
      simp only [phase,quat_pairing,quatLeft_neg,Matrix.neg_mulVec,pairing_neg,Real.cos_add,
        Real.cos_neg,Real.sin_neg]
      ring

    have symmetric_realization {I α : Type} [Fintype I] [Fintype α] [Nonempty α]
        (p : ℕ) (A : α → Matrix I I ℤ)
        (norm : ∀ a (w : I → ℤ), (∑ i, ((A a *ᵥ w) i:ℝ)^2) = (p:ℝ)^2*(∑ i, (w i:ℝ)^2)) :
        ∃ (j : ℕ) (G : Fin j → Matrix I I ℤ) (neg : Fin j → Fin j), 0 < j ∧
          Function.Involutive neg ∧ (∀ i, G (neg i) = -(G i)) ∧
          (∀ i (w : I → ℤ), (∑ t, ((G i *ᵥ w) t:ℝ)^2) = (p:ℝ)^2*(∑ t, (w t:ℝ)^2)) ∧
          ∀ (w : I → ℤ) (θ : I → ℝ),
            (1/(j:ℝ))*(∑ i, phase (G i *ᵥ w) θ) =
            (1/(Fintype.card α:ℝ))*(∑ a, phase (A a *ᵥ w) θ) := by
      classical
      let e := (Fintype.equivFin (α ⊕ α)).symm
      let f : α ⊕ α → Matrix I I ℤ := Sum.elim A (fun a => -A a)
      let neg (i : Fin (Fintype.card (α ⊕ α))) := e.symm ((e i).swap)
      refine ⟨_,fun i => f (e i),neg,Fintype.card_pos,?_,?_,?_,?_⟩
      · intro i
        simp [neg]
      · intro i
        dsimp [neg]
        rw [Equiv.apply_symm_apply]
        cases e i <;> simp [f]
      · intro i w
        change (∑ t, ((f (e i) *ᵥ w) t:ℝ)^2) = _
        rcases h : e i with a|a
        · exact norm a w
        · simpa [f,Matrix.neg_mulVec] using norm a w
      · intro w θ
        rw [e.sum_comp (fun v => phase (f v *ᵥ w) θ)]
        simp only [Fintype.card_sum,Fintype.sum_sum_type,f,Sum.elim_inl,Sum.elim_inr,
          Matrix.neg_mulVec,phase,pairing_neg,Real.cos_neg,Nat.cast_add]
        have nz : (Fintype.card α:ℝ) ≠ 0 := by positivity
        field_simp

    let avg {I : Type} [Fintype I] (f : I → ℝ) : ℝ :=
      (1/(Fintype.card I:ℝ))*∑ i, f i

    let pull {I : Type} [Fintype I] (A : Matrix I I ℤ) (θ : I → ℝ) (j : I) : ℝ :=
      ∑ i, (A i j:ℝ)*θ i

    let sim {I : Type} [Fintype I] (p : ℕ) (A : Matrix I I ℤ) : Prop :=
      ∀ w : I → ℤ, (∑ i, ((A *ᵥ w) i:ℝ)^2) = (p:ℝ)^2*(∑ i, (w i:ℝ)^2)

    have sim_comp {I : Type} [Fintype I] {p q : ℕ} {A B : Matrix I I ℤ}
        (hA : sim p A) (hB : sim q B) : sim (p*q) (A*B) := by
      intro w
      rw [← Matrix.mulVec_mulVec,hA,hB,Nat.cast_mul,mul_pow,mul_assoc]

    have phase_pull {I : Type} [Fintype I] (A : Matrix I I ℤ) (w : I → ℤ) (θ : I → ℝ) :
        phase (A *ᵥ w) θ = phase w (pull A θ) := by
      simp only [phase,pairing,pull,phase_transpose]

    have avg_prod {I J : Type} [Fintype I] [Fintype J] (f : I × J → ℝ) :
        avg f = avg (fun i => avg (fun j => f (i,j))) := by
      simp only [avg,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,← mul_sum]
      ring

    have avg_abs_le {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) (a : ℝ)
        (h : ∀ i, |f i| ≤ a) : |avg f| ≤ a := by
      have hp : (0:ℝ) < Fintype.card I := by positivity
      dsimp only [avg]
      rw [abs_mul,abs_of_pos (one_div_pos.mpr hp),one_div,← div_eq_inv_mul,div_le_iff₀ hp]
      calc
        _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : I, a := sum_le_sum (fun i _ => h i)
        _ = _ := by simp [mul_comm]

    have realize_kernel {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
        (n h p : ℕ) (R : ι → Matrix (Fin (4+n)) (Fin (4+n)) ℤ) (x : κ → Fin 4 → ℤ)
        (hR : ∀ i, sim h (R i)) (hx : ∀ j, (∑ s, (x j s)^2)=(p:ℤ)^2) :
        ∃ (j : ℕ) (G : Fin j → Matrix (Fin (4+n)) (Fin (4+n)) ℤ) (neg : Fin j → Fin j),
          0 < j ∧ Function.Involutive neg ∧ (∀ i, G (neg i) = -(G i)) ∧ (∀ i, sim (h*p) (G i)) ∧
          ∀ (w : Fin (4+n) → ℤ) (θ : Fin (4+n) → ℝ),
            avg (fun i => phase (G i *ᵥ w) θ) =
              avg (fun i => (Real.cos (p*pairing (tailN w) (tailN (pull (R i) θ)))) *
                avg (fun j => phase (quatLeft (x j) *ᵥ head4 w) (head4 (pull (R i) θ)))) := by
      classical
      let M (a : ι × κ × Bool) := R a.1 * quatMatrix n p (if a.2.2 then -(x a.2.1) else x a.2.1)
      have hn (a : ι × κ × Bool) : sim (h*p) (M a) := by
        apply sim_comp (hR a.1)
        apply quatMatrix_sim
        split <;> simpa using hx a.2.1
      obtain ⟨j,G,neg,hj,inv,hs,hnorm,he⟩ := symmetric_realization (h*p) M hn
      refine ⟨j,G,neg,hj,inv,hs,hnorm,?_⟩
      intro w θ
      change (1/(Fintype.card (Fin j):ℝ))*_ = _
      rw [Fintype.card_fin,he]
      change avg (fun i => phase (M i *ᵥ w) θ) = _
      rw [avg_prod]
      congr 1
      funext i
      rw [avg_prod]
      have piece (k : κ) :
          avg (fun z : Bool => phase (M (i,k,z) *ᵥ w) θ) =
          Real.cos (p*pairing (tailN w) (tailN (pull (R i) θ))) *
            phase (quatLeft (x k) *ᵥ head4 w) (head4 (pull (R i) θ)) := by
        dsimp only [avg]
        rw [Fintype.card_bool,Fintype.sum_bool]
        change (1/(2:ℝ))*(phase ((R i*quatMatrix n p (-(x k))) *ᵥ w) θ +
          phase ((R i*quatMatrix n p (x k)) *ᵥ w) θ) = _
        rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,phase_pull (R i),phase_pull (R i)]
        have h := quat_cos_pair n p (x k) w (pull (R i) θ)
        linarith only [h]
      simp_rw [piece]
      simp only [avg,← Finset.mul_sum]
      ring

    let sqR {I : Type} [Fintype I] (u : I → ℝ) : ℝ := ∑ i, (u i)^2

    let lengthZ {I : Type} [Fintype I] (w : I → ℤ) : ℝ :=
      Real.sqrt (sqR (fun i => (w i:ℝ)))

    have phase_integer_shift {I : Type} [Fintype I] (w z : I → ℤ) (θ : I → ℝ) :
        phase w (fun i => θ i-(z i:ℝ)) = phase w θ := by
      let k : ℤ := ∑ i, w i*z i
      have h : pairing w (fun i => θ i-(z i:ℝ)) = pairing w θ - (k:ℝ)*(2*Real.pi) := by
        simp only [k,pairing,mul_sub,sum_sub_distrib,Int.cast_sum,Int.cast_mul]
        ring
      dsimp only [phase]
      rw [h,Real.cos_sub_int_mul_two_pi]

    have avg_sub {I : Type} [Fintype I] (f g : I → ℝ) :
        avg f - avg g = avg (fun i => f i-g i) := by simp [avg,sum_sub_distrib,mul_sub]

    have sparse_avg {I : Type} [Fintype I] [Nonempty I] (B : Finset I) (e : ℝ) (he : 0 ≤ e)
        (f : I → ℝ) (all : ∀ i, |f i| ≤ 1) (outside : ∀ i ∉ B, |f i| ≤ e)
        (sparse : (B.card:ℝ) ≤ e*Fintype.card I) : |avg f| ≤ 2*e := by
      classical
      have hp : 0 < (Fintype.card I:ℝ) := by positivity
      have point (i : I) : |f i| ≤ e + (if i ∈ B then 1 else 0) := by
        by_cases h : i ∈ B
        · rw [if_pos h]; linarith [all i]
        · simpa [h] using outside i h
      have sum := Finset.sum_le_sum (s:=univ) (fun i _ => point i)
      simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_boole,
        filter_mem_eq_inter,Finset.univ_inter] at sum
      dsimp only [avg]
      rw [abs_mul,abs_of_pos (one_div_pos.mpr hp),one_div,← div_eq_inv_mul,div_le_iff₀ hp]
      have tri := abs_sum_le_sum_abs (s:=univ) (f:=f)
      nlinarith only [tri,sum,sparse]

    have head_pull_bound {ι : Type} [Fintype ι] (n : ℕ)
        (R : ι → Matrix (Fin (4+n)) (Fin (4+n)) ℤ) :
        ∃ K : ℝ, 0 < K ∧ ∀ i (θ : Fin (4+n) → ℝ),
          sqR (head4 (pull (R i) θ)) ≤ K*sqR θ := by
      let row (i : ι) := ∑ a : Fin 4, ∑ s, (R i s (finSumFinEquiv (Sum.inl a)):ℝ)^2
      have non (i : ι) : 0 ≤ row i := by dsimp [row]; positivity
      refine ⟨1+∑ i,row i,by linarith [sum_nonneg (s:=univ) (fun i _ => non i)],?_⟩
      intro i θ
      have ei := single_le_sum (s:=univ) (f:=row) (fun a _ => non a) (mem_univ i)
      calc
        _ ≤ row i * sqR θ := by
          dsimp [sqR,head4,pull,row]
          rw [sum_mul]
          exact sum_le_sum (fun a _ => sum_mul_sq_le_sq_mul_sq univ _ _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by dsimp [sqR]; positivity)

    have pull_scale {I : Type} [Fintype I] (A : Matrix I I ℤ) (θ : I → ℝ) (p : ℝ) :
        pull A (fun j => p*θ j) = fun j => p*pull A θ j := by
      funext j
      simp only [pull,mul_sum]
      apply sum_congr rfl
      intro i _
      ring

    have pairing_scale {I : Type} [Fintype I] (w : I → ℤ) (θ : I → ℝ) (p : ℝ) :
        pairing w (fun j => p*θ j) = p*pairing w θ := by
      dsimp only [pairing]
      simp_rw [mul_left_comm (w _:ℝ) p,← mul_sum]
      ring

    have pullback_grid {I J : Type} [Fintype I] [Fintype J]
        (D q : ℕ) (hD : 0 < D) (hq : 0 < q)
        (T : I → J → ℤ) (θ : I → ℝ) (y : J → ℝ)
        (hinv : ∀ i, ∑ j, (T i j:ℝ)*y j = (D:ℝ)*θ i)
        (z : J → ℤ) :
        ∃ v : I → ℤ, (∑ i, (θ i - (v i:ℝ)/(D*q:ℕ))^2) ≤
          ((∑ i, ∑ j, (T i j:ℝ)^2)/(D:ℝ)^2) *
            ∑ j, (y j - (z j:ℝ)/q)^2 := by
      classical
      let v (i : I) : ℤ := ∑ j, T i j * z j
      let e (j : J) := y j - (z j:ℝ)/q
      have dR : (0:ℝ) < D := by exact_mod_cast hD
      have qR : (0:ℝ) < q := by exact_mod_cast hq
      have coord (i : I) :
          θ i - (v i:ℝ)/(D*q:ℕ) = (∑ j, (T i j:ℝ)*e j)/D := by
        simp only [e,mul_sub,← mul_div_assoc,sum_sub_distrib,← sum_div,hinv]
        dsimp [v]
        push_cast
        field_simp
      refine ⟨v,?_⟩
      simp_rw [coord,div_pow]
      rw [← sum_div,div_mul_eq_mul_div,sum_mul]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply Finset.sum_le_sum
      intro i _
      exact sum_mul_sq_le_sq_mul_sq univ (fun j => (T i j:ℝ)) e

    have common_den {ι : Type} [Fintype ι] (r : ι → ℚ) :
        ∃ D : ℕ, 0 < D ∧ ∃ v : ι → ℤ, ∀ i, (v i:ℚ) = D * r i := by
      classical
      let D := ∏ i, (r i).den
      have hp : 0 < D := Finset.prod_pos (fun i _ => (r i).pos)
      refine ⟨D,hp,fun i => (r i).num * (D/(r i).den:ℕ),?_⟩
      intro i
      have hdvd : (r i).den ∣ D := Finset.dvd_prod_of_mem _ (mem_univ i)
      have he : (D/(r i).den:ℕ)*(r i).den = D := Nat.div_mul_cancel hdvd
      have hnum := Rat.num_div_den (r i)
      change (↑((r i).num * ((D / (r i).den:ℕ):ℤ)):ℚ) = D*r i
      simp only [Int.cast_mul,Int.cast_natCast]
      have eQ : ((D/(r i).den:ℕ):ℚ)*((r i).den:ℚ) = D := by exact_mod_cast he
      have ne : ((r i).den:ℚ) ≠ 0 := by exact_mod_cast (r i).den_nz
      calc
        _ = (D:ℚ) * (((r i).num:ℚ)/(r i).den) := by field_simp; linear_combination (r i).num * eQ
        _ = _ := congrArg (fun x : ℚ => D*x) hnum

    have integer_left_inverse {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : Matrix J I ℤ) (hinj : Function.Injective (A.map (Int.castRingHom ℚ)).mulVec) :
        ∃ D : ℕ, 0 < D ∧ ∃ B : Matrix I J ℤ,
          ∀ θ : I → ℝ, ∀ i, (∑ j, (B i j:ℝ) * ∑ s, (A j s:ℝ)*θ s) = D*θ i := by
      classical
      let A' := A.map (Int.castRingHom ℚ)
      obtain ⟨g,hg⟩ := A'.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
      let L := LinearMap.toMatrix' g
      have hL : L * A' = 1 := by
        have h := congrArg LinearMap.toMatrix' hg
        simpa only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id] using h
      obtain ⟨D,hD,v,hv⟩ := common_den (fun p : I × J => L p.1 p.2)
      let B : Matrix I J ℤ := Matrix.of (fun i j => v (i,j))
      have ent (i : I) (j : J) : (B i j:ℚ)=D*L i j := hv (i,j)
      have ident (i s : I) : (∑ j, (B i j:ℝ)*(A j s:ℝ)) = if i=s then D else 0 := by
        have e := congrArg (fun M : Matrix I I ℚ => M i s) hL
        change (∑ j, L i j * (A j s:ℚ)) = (1 : Matrix I I ℚ) i s at e
        have z : (∑ j, (B i j:ℚ)*(A j s:ℚ)) = (if i=s then (D:ℚ) else 0) := by
          simp_rw [ent,mul_assoc]
          rw [← mul_sum,e,Matrix.one_apply]
          split_ifs <;> simp
        exact_mod_cast z
      refine ⟨D,hD,B,?_⟩
      intro θ i
      simp_rw [mul_sum,← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← sum_mul,ident]
      simp

    have full_rank_major_arc {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : Matrix J I ℤ) (hinj : Function.Injective (A.map (Int.castRingHom ℚ)).mulVec) :
        ∃ D : ℕ, 0 < D ∧ ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → ∀ (θ : I → ℝ) (z : J → ℤ),
          ∃ v : I → ℤ, (∑ i, (θ i - (v i:ℝ)/(D*q:ℕ))^2) ≤ C *
            ∑ j, ((∑ s, (A j s:ℝ)*θ s) - (z j:ℝ)/q)^2 := by
      obtain ⟨D,hD,B,hB⟩ := integer_left_inverse A hinj
      let K := (∑ i, ∑ j, (B i j:ℝ)^2)/(D:ℝ)^2
      have hK : 0 ≤ K := by dsimp [K]; positivity
      refine ⟨D,hD,K+1,by positivity,?_⟩
      intro q hq θ z
      obtain ⟨v,hv⟩ := pullback_grid D q hD hq B θ _ (hB θ) z
      refine ⟨v,hv.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (show K ≤ K+1 by linarith) (by positivity)

    let away {I : Type} [Fintype I] (q : ℕ) (δ : ℝ) (θ : I → ℝ) : Prop :=
      ∀ z : I → ℤ, (∃ i, ¬ (q:ℤ) ∣ z i) → δ^2 ≤ ∑ i, (θ i-(z i:ℝ)/q)^2

    let nearInteger {I : Type} [Fintype I] (E : ℝ) (θ : I → ℝ) : Prop :=
      ∃ z : I → ℤ, (∑ i, (θ i-(z i:ℝ))^2) ≤ E

    have near_integer_of_good {I : Type} [Fintype I]
        (q : ℕ) (hq : 0 < q) (γ E : ℝ) (hE : E < γ^2) (θ : I → ℝ)
        (good : away q γ θ) (v : I → ℤ) (hv : (∑ i, (θ i-(v i:ℝ)/q)^2) ≤ E) :
        nearInteger E θ := by
      classical
      have divs : ∀ i, (q:ℤ) ∣ v i := by
        intro i
        by_contra h
        exact (not_lt_of_ge (good v ⟨i,h⟩)) (hv.trans_lt hE)
      choose z hz using divs
      refine ⟨z,?_⟩
      have he (i : I) : (v i:ℝ)/q = z i := by
        rw [hz]
        push_cast
        field_simp
      simpa only [he] using hv

    have uniform_major {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
        [DecidableEq I] [DecidableEq J] (A : K → Matrix J I ℤ)
        (hinj : ∀ k, Function.Injective ((A k).map (Int.castRingHom ℚ)).mulVec) :
        ∃ D : ℕ, 0 < D ∧ ∃ C : ℝ, 0 < C ∧
          ∀ q : ℕ, 0 < q → ∀ (θ : I → ℝ) (k : K) (z : J → ℤ),
            ∃ v : I → ℤ, (∑ i, (θ i - (v i:ℝ)/(D*q:ℕ))^2) ≤ C *
              ∑ j, ((∑ s, (A k j s:ℝ)*θ s) - (z j:ℝ)/q)^2 := by
      classical
      choose D hD C hC hf using (fun k => full_rank_major_arc (A k) (hinj k))
      let D₀ := ∏ k, D k
      let C₀ := 1 + ∑ k, C k
      have pos : 0 < D₀ := prod_pos (fun i _ => hD i)
      have cp : 0 < C₀ := by dsimp [C₀]; linarith [Finset.sum_nonneg (s:=univ) (fun i _ => (hC i).le)]
      refine ⟨D₀,pos,C₀,cp,?_⟩
      intro q hq θ k z
      obtain ⟨v,hv⟩ := hf k q hq θ z
      have div : D k ∣ D₀ := Finset.dvd_prod_of_mem _ (mem_univ k)
      obtain ⟨l,hl⟩ := div
      have lp : l ≠ 0 := by intro h; simp [hl,h] at pos
      refine ⟨fun i => (l:ℤ)*v i,?_⟩
      have e (i : I) : (((l:ℤ)*v i:ℤ):ℝ)/(D₀*q:ℕ) = (v i:ℝ)/(D k*q:ℕ) := by
        rw [hl]; push_cast
        field_simp
      simp only [e]
      refine hv.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have z := Finset.single_le_sum (s:=univ) (f:=C) (fun i _ => (hC i).le) (mem_univ k)
      dsimp [C₀]; linarith

    let mask {I J : Type} [DecidableEq J] (A : Matrix J I ℤ) (S : Finset J) : Matrix J I ℤ :=
      Matrix.of (fun j i => if j ∈ S then A j i else 0)

    have mask_injective_of_restriction {I J : Type} [Fintype I] [DecidableEq J]
        (A : Matrix J I ℤ) (S : Finset J)
        (h : Function.Injective (Matrix.of (fun (j : S) i => (A j.val i:ℚ))).mulVec) :
        Function.Injective ((mask A S).map (Int.castRingHom ℚ)).mulVec := by
      intro x y hxy
      apply h
      funext j
      have h' := congrFun hxy j.val
      simpa [Matrix.mulVec,dotProduct,mask,j.property] using h'

    have major_dichotomy {I J : Type} [Fintype I] [Fintype J]
        [DecidableEq I] [DecidableEq J] (A : Matrix J I ℤ) (b : ℝ)
        (rank : ∀ S : Finset J, b < S.card →
          Function.Injective (Matrix.of (fun (j : S) i => (A j.val i:ℚ))).mulVec) :
        ∃ D : ℕ, 0 < D ∧ ∃ C : ℝ, 0 < C ∧
        ∀ q : ℕ, 0 < q → ∀ (θ : I → ℝ) (γ η : ℝ),
          C * η^2 < γ^2 → away (D*q) γ θ →
          nearInteger (C*η^2) θ ∨
          ((Finset.univ.filter (fun j => ∃ z : ℤ, ((∑ i, (A j i:ℝ)*θ i)-(z:ℝ)/q)^2 ≤ η^2)).card:ℝ) ≤ b := by
      classical
      let K := {S : Finset J // b < S.card}
      obtain ⟨D,hD,C,hC,h⟩ := uniform_major (fun k : K => mask A k.val)
        (fun k => mask_injective_of_restriction A k.val (rank k.val k.property))
      let C₀ := C*(Fintype.card J+1)
      have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
      refine ⟨D,hD,C₀,hC₀,?_⟩
      intro q hq θ γ η small good
      let S := Finset.univ.filter (fun j => ∃ z : ℤ, ((∑ i, (A j i:ℝ)*θ i)-(z:ℝ)/q)^2 ≤ η^2)
      change _ ∨ (S.card:ℝ) ≤ b
      by_cases hS : (S.card:ℝ) ≤ b
      · exact Or.inr hS
      left
      let k : K := ⟨S,lt_of_not_ge hS⟩
      have ex (j : J) : ∃ z : ℤ, ((∑ i, (mask A S j i:ℝ)*θ i)-(z:ℝ)/q)^2 ≤ η^2 := by
        by_cases hjs : j ∈ S
        · have hz := (Finset.mem_filter.mp hjs).2
          simpa [mask,hjs] using hz
        · refine ⟨0,?_⟩
          simpa [mask,hjs] using sq_nonneg η
      choose z hz using ex
      have ee := sum_le_sum (s:=univ) (fun j _ => hz j)
      have err : (∑ j, ((∑ i, (mask A S j i:ℝ)*θ i)-(z j:ℝ)/q)^2) ≤
          (Fintype.card J:ℝ)*η^2 := by simpa using ee
      obtain ⟨v,hh⟩ := h q hq θ k z
      apply near_integer_of_good (D*q) (Nat.mul_pos hD hq) γ _ small θ good v
      refine hh.trans ?_
      have ee := mul_le_mul_of_nonneg_left err hC.le
      dsimp only [k,C₀]
      nlinarith only [ee,mul_nonneg hC.le (sq_nonneg η)]

    let omegaD (d : ℕ) (t : ℝ) : ℝ :=
      (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
      (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))

    let comparison {n : ℕ} (w : Fin (4+n) → ℤ) (u : Fin (4+n) → ℝ) : ℝ :=
      Real.cos (pairing (tailN w) (tailN u)) *
        omegaD 4 (lengthZ (head4 w)*Real.sqrt (sqR (head4 u)))

    let Design : Prop := ∀ n : ℕ, 0 < n → ∀ W : Finset (Fin (4+n) → ℤ),
        (∀ w ∈ W, head4 w ≠ 0) → ∀ e : ℝ, 0 < e →
        ∃ (h J : ℕ) (R : Fin J → Matrix (Fin (4+n)) (Fin (4+n)) ℤ), 0 < h ∧ 0 < J ∧
        (∀ i, sim h (R i)) ∧
        (∀ S : Finset (Fin J), e*J < S.card →
          Function.Injective (Matrix.of (fun (j : S) i =>
            ((R j.val i (finSumFinEquiv (Sum.inl (0:Fin 4)))):ℚ))).mulVec) ∧
        ∀ u : Fin (4+n) → ℝ, ∀ w ∈ W, |avg (fun i => comparison w (pull (R i) u)) -
          omegaD (4+n) (lengthZ w*((h:ℝ)*Real.sqrt (sqR u)))| ≤ e

    let Shell : Prop := ∀ W : Finset (Fin 4 → ℤ), (∀ w ∈ W, w ≠ 0) → ∀ e : ℝ, 0 < e →
        ∃ (q : ℕ) (C : ℝ), 0 < q ∧ 0 < C ∧ ∀ T M : ℝ,
        ∃ (p N : ℕ) (x : Fin N → Fin 4 → ℤ), M < p ∧ 0 < p ∧ 0 < N ∧
        (∀ j, (∑ s, (x j s)^2)=(p:ℤ)^2) ∧
        (∀ w ∈ W, ∀ u : Fin 4 → ℝ, sqR u ≤ T →
          |avg (fun j => phase (quatLeft (x j) *ᵥ w) (fun i => u i/p)) -
            omegaD 4 (lengthZ w*Real.sqrt (sqR u))| ≤ e) ∧
        ∀ w ∈ W, ∀ θ : Fin 4 → ℝ, (∀ z : Fin 4 → ℤ, (C/p)^2 ≤ sqR (fun i => θ i-(z i:ℝ)/q)) →
          |avg (fun j => phase (quatLeft (x j) *ᵥ w) θ)| ≤ e

    have omega_far (n : ℕ) (hn : 0 < n) (W : Finset (Fin (4+n) → ℤ))
        (hW : ∀ w ∈ W, head4 w ≠ 0) (e : ℝ) (he : 0 < e) :
        ∃ t : ℝ, 0 ≤ t ∧ ∀ w ∈ W, |omegaD (4+n) (lengthZ w*t)| ≤ e := by
      have hr (w : Fin (4+n) → ℤ) (hw : w ∈ W) : 0 < lengthZ w := by
        apply Real.sqrt_pos.mpr
        apply Finset.sum_pos'
        · exact fun i _ => sq_nonneg _
        · have h := hW w hw
          obtain ⟨i,hi⟩ := Function.ne_iff.mp h
          exact ⟨finSumFinEquiv (Sum.inl i),mem_univ _,sq_pos_of_ne_zero
            (by change (w (finSumFinEquiv (Sum.inl i)):ℝ) ≠ 0; exact_mod_cast (show w (finSumFinEquiv (Sum.inl i)) ≠ 0 from hi))⟩
      have hd : 5 ≤ ((4+n:ℕ):ℝ) := by exact_mod_cast (show 5 ≤ 4+n by omega)
      have hc := (Real.continuous_rpow_const (by linarith : 0 ≤ (((4+n:ℕ):ℝ)-3)/2)).comp
        (show Continuous (fun u : ℝ => 1-u^2) by fun_prop)
      have ht : Tendsto (omegaD (4+n)) atTop (𝓝 0) := by
        dsimp only [omegaD]
        simpa using (OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.decay _ hc).div_const
          (∫ u in (-1:ℝ)..1,(1-u^2)^((((4+n:ℕ):ℝ)-3)/2))
      have each (w : Fin (4+n) → ℤ) (hw : w ∈ W) :
          ∀ᶠ t : ℝ in atTop, |omegaD (4+n) (lengthZ w*t)| ≤ e := by
        have h := (ht.comp (tendsto_id.const_mul_atTop (hr w hw))).norm
        simpa [Function.comp_def,Real.norm_eq_abs] using h.eventually_le_const (by simpa using he : ‖(0:ℝ)‖ < e)
      exact ((eventually_ge_atTop (0:ℝ)).and ((Finset.eventually_all W).mpr each)).exists

    have radial_engine (design : Design) (shell : Shell)
        (n : ℕ) (hn : 0 < n) (W : Finset (Fin (4+n) → ℤ)) (hw : ∀ w ∈ W, head4 w ≠ 0)
        (δ : ℝ) (hδ : 0 < δ) :
        ∃ q : ℕ, 0 < q ∧ ∀ γ : ℝ, 0 < γ →
        ∃ (L j : ℕ) (G : Fin j → Matrix (Fin (4+n)) (Fin (4+n)) ℤ) (neg : Fin j → Fin j),
          0 < L ∧ 0 < j ∧ Function.Involutive neg ∧ (∀ i, G (neg i) = -(G i)) ∧ (∀ i, sim L (G i)) ∧
          ∀ θ, away q γ θ → ∃ τ : ℝ, 0 ≤ τ ∧ ∀ w ∈ W,
            |avg (fun i => phase (G i *ᵥ w) θ) - omegaD (4+n) (lengthZ w*τ)| ≤ δ := by
      classical
      let e := δ/4
      have he : 0 < e := by dsimp [e]; positivity
      obtain ⟨h,J,R,hh,hJ,hsim,hrank,hr⟩ := design n hn W hw e he
      have : NeZero J := ⟨hJ.ne'⟩
      let W4 := W.image head4
      have w4 (w : Fin 4 → ℤ) (h : w ∈ W4) : w ≠ 0 := by
        obtain ⟨v,hv,rfl⟩ := mem_image.mp h
        exact hw v hv
      obtain ⟨q,C,hq,hC,ar⟩ := shell W4 w4 e he
      let A : Matrix (Fin J) (Fin (4+n)) ℤ :=
        Matrix.of (fun i s => R i s (finSumFinEquiv (Sum.inl (0:Fin 4))))
      obtain ⟨D,hD,V,hV,split⟩ := major_dichotomy A (e*J) hrank
      obtain ⟨K,hK,hK'⟩ := head_pull_bound n R
      obtain ⟨τfar,htfar,hfar⟩ := omega_far n hn W hw e he
      refine ⟨D*q,Nat.mul_pos hD hq,?_⟩
      intro γ hγ
      obtain ⟨p,N,x,big,hp,hN,hx,localEst,farEst⟩ := ar (K*V*C^2) (Real.sqrt V*C/γ)
      have : NeZero N := ⟨hN.ne'⟩
      have pR : 0 < (p:ℝ) := by exact_mod_cast hp
      have err : V*(C/(p:ℝ))^2 < γ^2 := by
        have h := (div_lt_iff₀ hγ).mp big
        have hi : Real.sqrt V*(C/(p:ℝ)) < γ := by
          rw [← mul_div_assoc,div_lt_iff₀ pR]
          linarith
        have hhi := sq_lt_sq' (by nlinarith only [hγ,show 0 ≤ Real.sqrt V*(C/(p:ℝ)) by positivity]) hi
        rwa [mul_pow,Real.sq_sqrt hV.le] at hhi
      obtain ⟨j,G,neg,hj,inv,sgn,norm,repr⟩ := realize_kernel n h p R x hsim hx
      refine ⟨h*p,j,G,neg,Nat.mul_pos hh hp,hj,inv,sgn,norm,?_⟩
      intro θ good
      rcases split q hq θ γ (C/p) err good with near|few
      · obtain ⟨z,hz⟩ := near
        let θ₀ (s : Fin (4+n)) := θ s-(z s:ℝ)
        let u (s : Fin (4+n)) := (p:ℝ)*θ₀ s
        refine ⟨(h:ℝ)*Real.sqrt (sqR u),by positivity,?_⟩
        intro w hmem
        have h4 : head4 w ∈ W4 := mem_image_of_mem _ hmem
        have shifted : avg (fun i => phase (G i *ᵥ w) θ) = avg (fun i => phase (G i *ᵥ w) θ₀) := by
          congr 1
          funext i
          exact (phase_integer_shift _ z θ).symm
        rw [shifted,repr]
        have atI (i : Fin J) :
            |Real.cos (p*pairing (tailN w) (tailN (pull (R i) θ₀))) *
              avg (fun j => phase (quatLeft (x j) *ᵥ head4 w) (head4 (pull (R i) θ₀))) -
              comparison w (pull (R i) u)| ≤ e := by
          let b := head4 (pull (R i) θ₀)
          let s : Fin 4 → ℝ := fun l => (p:ℝ)*b l
          have hs : sqR s = (p:ℝ)^2*sqR b := by simp [s,sqR,mul_pow,Finset.mul_sum]
          have hz' : sqR θ₀ ≤ V*(C/p)^2 := hz
          have bound := (hK' i θ₀).trans (mul_le_mul_of_nonneg_left hz' hK.le)
          have hT : sqR s ≤ K*V*C^2 := by
            rw [hs]
            calc
              _ ≤ (p:ℝ)^2*(K*(V*(C/p)^2)) := mul_le_mul_of_nonneg_left bound (sq_nonneg _)
              _ = _ := by field_simp
          have local' := localEst (head4 w) h4 s hT
          have bs : (fun l => s l/(p:ℝ)) = b := by funext l; dsimp [s]; field_simp
          rw [bs] at local'
          have ru : pull (R i) u = fun j => (p:ℝ) * pull (R i) θ₀ j := pull_scale _ _ _
          have tail : tailN (pull (R i) u) = fun j => (p:ℝ)*tailN (pull (R i) θ₀) j := by rw [ru]
          have head : head4 (pull (R i) u) = s := by rw [ru]
          dsimp only [comparison]
          rw [tail,head,pairing_scale,← mul_sub,abs_mul]
          exact (mul_le_mul (Real.abs_cos_le_one _) local' (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have m := avg_abs_le _ e atI
        rw [← avg_sub] at m
        have htotal := abs_sub_le
          (avg (fun i => Real.cos (p*pairing (tailN w) (tailN (pull (R i) θ₀))) *
            avg (fun j => phase (quatLeft (x j) *ᵥ head4 w) (head4 (pull (R i) θ₀)))))
          (avg (fun i => comparison w (pull (R i) u)))
          (omegaD (4+n) (lengthZ w*((h:ℝ)*Real.sqrt (sqR u))))
        have hr' := hr u w hmem
        dsimp only [e] at m hr'
        linarith only [htotal,m,hr',hδ]
      · refine ⟨τfar,htfar,?_⟩
        intro w hmem
        have h4 : head4 w ∈ W4 := mem_image_of_mem _ hmem
        let B := Finset.univ.filter (fun j => ∃ z : ℤ,
          ((∑ i, (A j i:ℝ)*θ i)-(z:ℝ)/q)^2 ≤ (C/p)^2)
        let val (i : Fin J) := Real.cos (p*pairing (tailN w) (tailN (pull (R i) θ))) *
          avg (fun j => phase (quatLeft (x j) *ᵥ head4 w) (head4 (pull (R i) θ)))
        have upper (i : Fin J) : |val i| ≤ 1 := by
          dsimp only [val]
          rw [abs_mul]
          exact (mul_le_mul (Real.abs_cos_le_one _) (avg_abs_le _ 1 (fun _ => Real.abs_cos_le_one _))
            (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have sm (i : Fin J) (hi : i ∉ B) : |val i| ≤ e := by
          have far (z : Fin 4 → ℤ) : (C/(p:ℝ))^2 ≤ sqR (fun s => head4 (pull (R i) θ) s-(z s:ℝ)/q) := by
            have h0 : (C/(p:ℝ))^2 ≤ ((∑ l, (A i l:ℝ)*θ l)-(z 0:ℝ)/q)^2 := by
              by_contra! hh
              exact hi (Finset.mem_filter.mpr ⟨mem_univ _,z 0,hh.le⟩)
            exact h0.trans (Finset.single_le_sum (s:=univ)
              (f:=fun s => (head4 (pull (R i) θ) s-(z s:ℝ)/q)^2) (fun _ _ => sq_nonneg _) (mem_univ 0))
          have h := farEst _ h4 _ far
          dsimp only [val]
          rw [abs_mul]
          exact (mul_le_mul (Real.abs_cos_le_one _) h (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have h := sparse_avg B e he.le val upper sm (by simpa using few)
        rw [repr]
        change |avg val - _| ≤ δ
        have h1 := hfar w hmem
        have tri := abs_sub (avg val) (omegaD (4+n) (lengthZ w*τfar))
        dsimp only [e] at h h1
        linarith only [tri,h,h1,hδ]

    have radial_reduction : Design → Shell →
        OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.H2 := by
      intro hD hS
      dsimp only [OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.H2]
      intro d hd
      obtain ⟨n,rfl⟩ : ∃ n : ℕ, d = 4+n := ⟨d-4,by omega⟩
      intro W δ hδ first
      have hw (w : Fin (4+n) → ℤ) (h : w ∈ W) : head4 w ≠ 0 := by
        obtain ⟨i,hi,hn⟩ := first w h
        let k : Fin 4 := ⟨i.val,hi⟩
        have eq : finSumFinEquiv (Sum.inl k) = i := Fin.ext rfl
        intro z
        have he := congrFun z k
        exact hn (by simpa only [head4,eq,Pi.zero_apply] using he)
      obtain ⟨q,hq,h⟩ := radial_engine hD hS n (by omega) W hw δ hδ
      refine ⟨q,hq,?_⟩
      intro γ hγ
      obtain ⟨L,j,G,neg,hL,hj,inv,sgn,hn,hw⟩ := h γ hγ
      refine ⟨L,j,G,neg,hL,hj,inv,sgn,hn,?_⟩
      intro θ good
      obtain ⟨τ,ht,hw⟩ := hw θ good
      refine ⟨τ,ht,?_⟩
      intro w hmem
      simpa only [avg,Fintype.card_fin,phase,pairing,omegaD,lengthZ,sqR] using hw w hmem

    let quatRight (w : Fin 4 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
      !![w 0, -w 1, -w 2, -w 3;
         w 1, w 0, w 3, -w 2;
         w 2, -w 3, w 0, w 1;
         w 3, w 2, -w 1, w 0]

    have quatRight_action (w x : Fin 4 → ℤ) :
        quatLeft x *ᵥ w = quatRight w *ᵥ x := by
      funext i
      fin_cases i <;> simp [quatLeft,quatRight,Matrix.mulVec,dotProduct,Fin.sum_univ_four] <;> ring

    have quat_transpose_norm {K : Type} [CommRing K] (w : Fin 4 → ℤ) (u : Fin 4 → K) :
        (∑ i, ((((quatRight w)ᵀ.map (Int.castRingHom K)) *ᵥ u) i)^2) =
          (∑ i, (w i : K)^2) * (∑ i, (u i)^2) := by
      simp [quatRight,Matrix.mulVec,dotProduct,Fin.sum_univ_four,Matrix.transpose_apply]
      ring

    have quatRight_pull_norm (w : Fin 4 → ℤ) (u : Fin 4 → ℝ) :
        sqR (pull (quatRight w) u) = sqR (fun i => (w i:ℝ)) * sqR u := by
      exact quat_transpose_norm w u

    have quatRight_transpose_injective (w : Fin 4 → ℤ) (hw : w ≠ 0) :
        Function.Injective (((quatRight w)ᵀ.map (Int.castRingHom ℚ)).mulVec) := by
      intro x y h
      have hzero : (((quatRight w)ᵀ.map (Int.castRingHom ℚ)) *ᵥ (x-y)) = 0 := by
        rw [Matrix.mulVec_sub,h,sub_self]
      have hn := quat_transpose_norm w (x-y)
      rw [hzero] at hn
      simp only [Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),sum_const_zero] at hn
      have hwpos : 0 < ∑ i, (w i : ℚ)^2 := by
        obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
        have hz : (w i:ℚ) ≠ 0 := by exact_mod_cast (show w i ≠ 0 from hi)
        exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hz⟩
      have hxy := (mul_eq_zero.mp hn.symm).resolve_left hwpos.ne'
      funext i
      have hi := Finset.single_le_sum (s:=univ) (f:=fun j => ((x-y) j)^2)
        (fun _ _ => sq_nonneg _) (mem_univ i)
      rw [hxy] at hi
      change (x i-y i)^2 ≤ 0 at hi
      nlinarith [sq_nonneg (x i-y i)]

    have shell_of_smooth : Shell := by
      classical
      intro W hW e he
      obtain ⟨q,C,hq,hC,estimates⟩ := hs e he
      obtain ⟨D,hD,K,hK,hgrid⟩ := uniform_major (fun w : W => (quatRight w.val)ᵀ)
        (fun w => quatRight_transpose_injective w.val (hW w.val w.property))
      refine ⟨D*q, Real.sqrt K*C, Nat.mul_pos hD hq, mul_pos (Real.sqrt_pos.mpr hK) hC, ?_⟩
      intro T M
      let L : ℝ := ∑ w ∈ W, sqR (fun i => (w i:ℝ))
      obtain ⟨p,N,x,hM,hp,hN,hnorm,hlocal,hminor⟩ := estimates (L * max T 0) M
      have havg (w : Fin 4 → ℤ) (θ : Fin 4 → ℝ) :
          avg (fun j => phase (quatLeft (x j) *ᵥ w) θ) = shellMean x (pull (quatRight w) θ) := by
        simp_rw [quatRight_action,phase_pull]
        rfl
      refine ⟨p,N,x,hM,hp,hN,hnorm,?_,?_⟩
      · intro w hw u hu
        have heval : pull (quatRight w) (fun i => u i / (p:ℝ)) =
            fun i => pull (quatRight w) u i / (p:ℝ) := by
          funext i
          simp only [pull, ← mul_div_assoc, Finset.sum_div]
        have hlen : sqR (fun i => (w i:ℝ)) ≤ L :=
          Finset.single_le_sum (s:=W) (f:=fun w => sqR (fun i => (w i:ℝ)))
            (fun i _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hw
        have hbound : sqR (pull (quatRight w) u) ≤ L * max T 0 := by
          rw [quatRight_pull_norm]
          exact mul_le_mul hlen (hu.trans (le_max_left _ _))
            (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
            ((Finset.sum_nonneg (fun _ _ => sq_nonneg _)).trans hlen)
        have hr := hlocal (pull (quatRight w) u) hbound
        change |shellMean x (fun j => pull (quatRight w) u j / (p:ℝ)) -
          omegaD 4 (Real.sqrt (sqR (pull (quatRight w) u)))| ≤ e at hr
        rw [havg, heval]
        have hw0 : 0 ≤ sqR (fun i => (w i:ℝ)) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        rw [quatRight_pull_norm, Real.sqrt_mul hw0] at hr
        exact hr
      · intro w hw θ hθ
        rw [havg]
        apply hminor
        intro z
        obtain ⟨v,hv⟩ := hgrid q hq θ ⟨w,hw⟩ z
        have hlow := hθ v
        change sqR _ ≤ K * sqR (fun i => pull (quatRight w) θ i-(z i:ℝ)/q) at hv
        have hscale : (Real.sqrt K*C/(p:ℝ))^2 = K*(C/p)^2 := by
          rw [mul_div_assoc, mul_pow, Real.sq_sqrt hK.le]
        rw [hscale] at hlow
        exact (mul_le_mul_iff_right₀ hK).mp (hlow.trans hv)

    exact radial_reduction hdesign shell_of_smooth

  let quaternionShell (p : ℕ) : Finset (Quaternion ℤ) :=
    let N := p^2
    let I := Finset.Icc (-(N:ℤ)) (N:ℤ)
    ((I ×ˢ (I ×ˢ (I ×ˢ I))).map (Quaternion.equivProd ℤ).symm.toEmbedding).filter
      (fun q => Quaternion.normSq q = N)

  let quaternionVector (q : Quaternion ℤ) : ZVec4 := ![q.re,q.imI,q.imJ,q.imK]

  have quaternionShell_nonempty (p : ℕ) (hp : 0 < p) : (quaternionShell p).Nonempty := by
    let z : Quaternion ℤ := ⟨p,0,0,0⟩
    refine ⟨z, Finset.mem_filter.mpr ⟨?_,?_⟩⟩
    · rw [Finset.mem_map_equiv]
      simp only [Finset.mem_product, Finset.mem_Icc]
      change (-((p^2:ℕ):ℤ) ≤ p ∧ (p:ℤ) ≤ (p^2:ℕ)) ∧
        (-((p^2:ℕ):ℤ) ≤ 0 ∧ (0:ℤ) ≤ (p^2:ℕ)) ∧
        (-((p^2:ℕ):ℤ) ≤ 0 ∧ (0:ℤ) ≤ (p^2:ℕ)) ∧
        -((p^2:ℕ):ℤ) ≤ 0 ∧ (0:ℤ) ≤ (p^2:ℕ)
      push_cast
      have h : (1:ℤ) ≤ p := by exact_mod_cast hp
      have pp : (p:ℤ) ≤ (p:ℤ)^2 := by nlinarith [mul_nonneg (by omega : 0 ≤ (p:ℤ)) (by omega : 0 ≤ (p:ℤ)-1)]
      have zeroPair : -(p:ℤ)^2 ≤ 0 ∧ 0 ≤ (p:ℤ)^2 := ⟨neg_nonpos.mpr (sq_nonneg _),sq_nonneg _⟩
      exact ⟨⟨by linarith [zeroPair.1],pp⟩,zeroPair,zeroPair,zeroPair⟩
    · calc
        Quaternion.normSq z = (p:ℤ)^2 + 0^2 + 0^2 + 0^2 := Quaternion.normSq_def' z
        _ = _ := by simp

  have minorShell_of_raw (raw : H1) :
      MinorShell := by
    classical
    intro e he
    obtain ⟨q,C,hq,hC,P,hP⟩ := raw e he
    refine ⟨q,C,hq,hC,?_⟩
    intro M
    obtain ⟨m,hm⟩ := exists_nat_gt M
    obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (max P (max m 3))
    have hPp : P ≤ p := (le_max_left _ _).trans hp
    have hmp : m ≤ p := ((le_max_left _ _).trans (le_max_right _ _)).trans hp
    have h3p : 3 ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hp
    let S := ↥(quaternionShell p)
    let x (i : Fin (Fintype.card S)) := quaternionVector ((Fintype.equivFin S).symm i).val
    have posS : 0 < Fintype.card S := Fintype.card_pos_iff.mpr
      (by obtain ⟨z,hz⟩ := quaternionShell_nonempty p prime.pos; exact ⟨⟨z,hz⟩⟩)
    refine ⟨p,Fintype.card S,x,hm.trans_le (by exact_mod_cast hmp),prime.pos,posS,?_,?_⟩
    · intro i
      let z := (Fintype.equivFin S).symm i
      have norm : Quaternion.normSq z.val = (p^2:ℕ) := (Finset.mem_filter.mp z.property).2
      simpa [x,z,quaternionVector,Fin.sum_univ_four,Quaternion.normSq_def'] using norm
    · intro θ far
      have estimate := hP p hPp prime (by omega) θ far
      change |(1/(Fintype.card S : ℝ)) * ∑ z : S, phase4 (quaternionVector z.val) θ| ≤ e at estimate
      unfold shellMean
      simp only [Fintype.card_fin]
      rw [(Fintype.equivFin S).symm.sum_comp (fun z => phase4 (quaternionVector z.val) θ)]
      exact estimate

  have omega4_decay (e : ℝ) (he : 0 < e) :
      ∃ D : ℝ, ∀ t : ℝ, D ≤ t → |omega4 t| ≤ e := by
    let g (u : ℝ) := (1-u^2)^(((4:ℝ)-3)/2)
    have cg : Continuous g := (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ (4-3)/2)).comp
      (show Continuous (fun u : ℝ => 1-u^2) by fun_prop)
    have limit : Tendsto omega4 atTop (𝓝 0) := by
      change Tendsto (fun t => (∫ u in (-1:ℝ)..1, Real.cos (2*Real.pi*t*u)*g u) /
        (∫ u in (-1:ℝ)..1, g u)) atTop (𝓝 0)
      simpa only [omega4, g, zero_div] using
        (OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.decay g cg).div_const
          (∫ u in (-1:ℝ)..1, g u)
    exact eventually_atTop.mp (by simpa only [Real.norm_eq_abs, norm_zero] using
      limit.norm.eventually_le_const (by simpa using he : ‖(0:ℝ)‖ < e))

  let IMat4 := Matrix (Fin 4) (Fin 4) ℤ

  let intPull (B : IMat4) (u : Vec4) : Vec4 := fun i => ∑ j, (B j i : ℝ)*u j

  let finiteMean {I : Type} [Fintype I] (f : I → ℝ) : ℝ :=
    (1/(Fintype.card I : ℝ))*∑ i, f i

  let cubaturePhase (B : IMat4) (m : ℕ) (u v : Vec4) : ℝ :=
    Real.cos (2*Real.pi*∑ j, u j * ((∑ k, (B j k:ℝ)*v k)/(m:ℝ)))

  let gram4 (B : IMat4) (m : ℕ) : Prop :=
    B.transpose * B = (m:ℤ)^2 • 1 ∧ B * B.transpose = (m:ℤ)^2 • 1

  let IntegerCubature : Prop := ∀ T : ℝ, 0 < T → ∀ e : ℝ, 0 < e →
    ∃ (m J : ℕ) (B : Fin J → IMat4), 0 < m ∧ 0 < J ∧ (∀ i, gram4 (B i) m) ∧
      ∀ (u v : Vec4), sqVec u ≤ T → sqVec v = 1 →
        |finiteMean (fun i => cubaturePhase (B i) m u v) - omega4 (Real.sqrt (sqVec u))| ≤ e

  have common_denominator {ι : Type} [Fintype ι] (r : ι → ℚ) :
      ∃ m : ℕ, 0 < m ∧ ∃ b : ι → ℤ, ∀ j, (b j : ℝ) = (m : ℝ) * (r j : ℝ) := by
    classical
    let m := ∏ j, (r j).den
    have hm : 0 < m := Finset.prod_pos (fun j _ => (r j).den_pos)
    have dvd (j : ι) : (r j).den ∣ m := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    choose k hk using dvd
    refine ⟨m, hm, fun j => (r j).num * (k j : ℤ), ?_⟩
    intro j
    rw [hk j, Rat.cast_def]
    push_cast
    have hn : ((r j).den : ℝ) ≠ 0 := by exact_mod_cast (r j).den_ne_zero
    field_simp

  have lift_product {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)
      {X Y : Matrix ι ι ℤ} {A C : Matrix ι ι ℝ}
      (hx : ∀ i j, (X i j : ℝ) = (m:ℝ)*A i j)
      (hy : ∀ i j, (Y i j : ℝ) = (m:ℝ)*C i j) (hac : A*C = 1) :
      X*Y = (m:ℤ)^2 • (1 : Matrix ι ι ℤ) := by
    ext i j
    have h := congrArg (fun M : Matrix ι ι ℝ => M i j) hac
    change (∑ k, A i k * C k j) = (1 : Matrix ι ι ℝ) i j at h
    apply Int.cast_injective (α := ℝ)
    change ((∑ k, X i k * Y k j : ℤ) : ℝ) = (((m : ℤ)^2*((1 : Matrix ι ι ℤ) i j):ℤ):ℝ)
    push_cast
    simp_rw [hx, hy]
    calc
      _ = (m : ℝ)^2 * ∑ k, A i k * C k j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      _ = _ := by rw [h]; by_cases eq : i = j <;> simp [Matrix.one_apply,eq]

  have clear_orthogonal_family {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
      (O : κ → Matrix.unitaryGroup ι ℝ)
      (rational : ∀ k i j, ∃ r : ℚ, (O k).val i j = (r:ℝ)) :
      ∃ m : ℕ, 0 < m ∧ ∃ B : κ → Matrix ι ι ℤ,
        (∀ k i j, (B k i j:ℝ) = (m:ℝ) * (O k).val i j) ∧
        (∀ k, (B k)ᵀ * B k = (m:ℤ)^2 • (1 : Matrix ι ι ℤ)) ∧
        (∀ k, B k * (B k)ᵀ = (m:ℤ)^2 • (1 : Matrix ι ι ℤ)) := by
    classical
    choose r hr using rational
    obtain ⟨m,hm,b,hb⟩ := common_denominator (fun a : κ × ι × ι => r a.1 a.2.1 a.2.2)
    let B (k : κ) : Matrix ι ι ℤ := Matrix.of (fun i j => b (k,i,j))
    have scale (k : κ) (i j : ι) : (B k i j : ℝ) = (m:ℝ)*(O k).val i j := by
      rw [hr k i j]
      exact hb (k,i,j)
    refine ⟨m,hm,B,scale,?_,?_⟩
    · intro k
      exact lift_product m (A := (O k).valᵀ) (C := (O k).val)
        (fun i j => scale k j i) (scale k) (by
          simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using (O k).property.1)
    · intro k
      exact lift_product m (A := (O k).val) (C := (O k).valᵀ)
        (scale k) (fun i j => scale k j i) (by
          simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using (O k).property.2)

  have integerCubature_of_rational (shell : ∀ (T e : ℝ), 0 < T → 0 < e →
      ∃ n : ℕ, 0 < n ∧ ∃ O : Fin n → Matrix.unitaryGroup (Fin 4) ℝ,
        (∀ i k j, ∃ q : ℚ, (O i).val k j = (q:ℝ)) ∧
        ∀ u v : Fin 4 → ℝ, sqVec u ≤ T → sqVec v = 1 →
          |(n:ℝ)⁻¹ * ∑ i, Real.cos (2*Real.pi*(∑ k, u k * ((O i).val *ᵥ v) k)) -
            omega4 (Real.sqrt (sqVec u))| ≤ e) : IntegerCubature := by
    intro T hT e he
    obtain ⟨N, hN, O, rational, bound⟩ := shell T e hT he
    obtain ⟨m, hm, B, entries, leftGram, rightGram⟩ :=
      clear_orthogonal_family O rational
    refine ⟨m,N,B,hm,hN,fun i => ⟨leftGram i,rightGram i⟩, ?_⟩
    intro u v hu hv
    have mpos : (0:ℝ) < m := by exact_mod_cast hm
    have component (i : Fin N) (j : Fin 4) :
        (∑ k, (B i j k:ℝ)*v k)/(m:ℝ) = ((O i).val *ᵥ v) j := by
      apply (div_eq_iff mpos.ne').mpr
      change (∑ k, (B i j k:ℝ)*v k) = (∑ k, (O i).val j k*v k) * (m:ℝ)
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [entries]; ring
    simpa only [finiteMean,Fintype.card_fin, one_div,cubaturePhase,component] using bound u v hu hv

  let sq4 (u : Fin 4 → ℝ) : ℝ := ∑ i, (u i)^2

  let pull4 (B : Matrix (Fin 4) (Fin 4) ℤ) (u : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
    ∑ j, (B j i : ℝ)*u j

  let real4 (B : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℝ :=
    fun i j => (B i j : ℝ)

  have real4_gram {B D : Matrix (Fin 4) (Fin 4) ℤ} {m : ℕ}
      (h : B*D = (m:ℤ)^2 • (1 : Matrix (Fin 4) (Fin 4) ℤ)) :
      real4 B * real4 D = (m:ℝ)^2 • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    change (∑ k, (B i k:ℝ)*(D k j:ℝ)) = _
    have hh := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℤ => A i j) h
    change (B*D) i j = _ at hh
    by_cases e : i = j
    · subst j
      simp [Matrix.mul_apply, real4, smul_eq_mul] at hh ⊢
      exact_mod_cast hh
    · simp [Matrix.mul_apply, real4, smul_eq_mul, e] at hh ⊢
      exact_mod_cast hh

  have sq4_pull {B : Matrix (Fin 4) (Fin 4) ℤ} {m : ℕ}
      (h : B*B.transpose = (m:ℤ)^2 • (1 : Matrix (Fin 4) (Fin 4) ℤ))
      (u : Fin 4 → ℝ) : sq4 (pull4 B u) = (m:ℝ)^2 * sq4 u := by
    let R := real4 B
    have hr : R * R.transpose = (m:ℝ)^2 • 1 := real4_gram h
    have sqDot (v : Fin 4 → ℝ) : sq4 v = dotProduct v v := by simp [sq4, dotProduct, pow_two]
    rw [sqDot, sqDot]
    change (R.transpose *ᵥ u) ⬝ᵥ (R.transpose *ᵥ u) = _
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hr,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]

  have integer_row_norm {B : Matrix (Fin 4) (Fin 4) ℤ} {m : ℕ}
      (left : B.transpose*B = (m:ℤ)^2 • (1 : Matrix (Fin 4) (Fin 4) ℤ))
      (z : Fin 4 → ℤ) : (∑ j, ((B *ᵥ z) j)^2) = (m:ℤ)^2 * (∑ j, (z j)^2) := by
    have trans : (B *ᵥ z) ᵥ* B = B.transpose *ᵥ (B *ᵥ z) := by
      simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose B.transpose (B *ᵥ z)
    calc
      _ = (B *ᵥ z) ⬝ᵥ (B *ᵥ z) := by simp [dotProduct, pow_two]
      _ = _ := by
        rw [Matrix.dotProduct_mulVec, trans, Matrix.mulVec_mulVec, left,
          Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]
        simp [dotProduct, pow_two]

  have grid_pull_transfer {B : Matrix (Fin 4) (Fin 4) ℤ} {m : ℕ} (hm : 0 < m)
      (left : B.transpose*B = (m:ℤ)^2 • (1 : Matrix (Fin 4) (Fin 4) ℤ))
      (right : B*B.transpose = (m:ℤ)^2 • (1 : Matrix (Fin 4) (Fin 4) ℤ))
      {C q p : ℝ} (hq : 0 < q) (hp : 0 < p) (θ : Fin 4 → ℝ)
      (far : ∀ z : Fin 4 → ℤ, (C/((m:ℝ)*p))^2 ≤ sq4 (fun i => θ i - (z i:ℝ)/((m:ℝ)^2*q))) :
      ∀ v : Fin 4 → ℤ, (C/p)^2 ≤ sq4 (fun i => pull4 B θ i - (v i:ℝ)/q) := by
    intro v
    let R := real4 B
    let w (i : Fin 4) : ℝ := v i
    let z := B *ᵥ v
    have mr : 0 < (m:ℝ) := by exact_mod_cast hm
    have hl : R.transpose * R = (m:ℝ)^2 • 1 := real4_gram left
    have castZ (i : Fin 4) : (z i:ℝ) = (R *ᵥ w) i := by
      simp [z, R, w, Matrix.mulVec, dotProduct, real4]
    let x := θ - (((m:ℝ)^2*q)⁻¹ • (R *ᵥ w))
    have hx : (fun i => θ i - (z i:ℝ)/((m:ℝ)^2*q)) = x := by
      funext i
      simp only [x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, castZ, div_eq_mul_inv]
      ring
    have mapped : pull4 B x = fun i => pull4 B θ i - (v i:ℝ)/q := by
      change R.transpose *ᵥ (θ - (((m:ℝ)^2*q)⁻¹ • (R *ᵥ w))) = _
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hl, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      funext i
      change pull4 B θ i - ((m:ℝ)^2*q)⁻¹*((m:ℝ)^2*(v i:ℝ)) = _
      field_simp [mr.ne', hq.ne']
    have h := far z
    rw [hx] at h
    rw [← mapped, sq4_pull right]
    calc
      (C/p)^2 = (m:ℝ)^2*(C/((m:ℝ)*p))^2 := by field_simp [hp.ne', mr.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)

  have component_sq_le (u : Fin 4 → ℝ) (i : Fin 4) : (u i)^2 ≤ sq4 u :=
    Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)

  have grid_shell_separation {C T p q : ℝ} (hC : 0 ≤ C) (hp : 0 < p) (hq : 0 < q)
      (u : Fin 4 → ℝ) (lo : C ≤ Real.sqrt (sq4 u)) (hi : Real.sqrt (sq4 u) ≤ Real.sqrt T)
      (hsep : 2*q*max (Real.sqrt T) C ≤ p) (z : Fin 4 → ℤ) :
      (C/p)^2 ≤ sq4 (fun i => u i/p-(z i:ℝ)/q) := by
    have sqpos : 0 ≤ sq4 u := Finset.sum_nonneg (fun i _ => sq_nonneg (u i))
    by_cases hz : z = 0
    · subst z
      have he : sq4 (fun i => u i/p-((0 : Fin 4 → ℤ) i:ℝ)/q) = sq4 u/p^2 := by
        simp [sq4, div_pow, Finset.sum_div]
      rw [he, div_pow]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact (pow_le_pow_left₀ hC lo 2).trans_eq (Real.sq_sqrt sqpos)
    · obtain ⟨i, hzi⟩ : ∃ i, z i ≠ 0 := by
        by_contra! h
        exact hz (funext h)
      have abs1 : 1 ≤ |(z i : ℝ)| := by
        rcases lt_or_gt_of_ne hzi with hn | hn
        · rw [abs_of_neg (by exact_mod_cast hn)]
          exact_mod_cast (show (1:ℤ) ≤ -(z i) by omega)
        · rw [abs_of_pos (by exact_mod_cast hn)]
          exact_mod_cast (show (1:ℤ) ≤ z i by omega)
      have comp : |u i| ≤ Real.sqrt T :=
        (by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (component_sq_le u i) :
          |u i| ≤ Real.sqrt (sq4 u)) |>.trans hi
      have hmax : q*(Real.sqrt T+C) ≤ p := by
        nlinarith only [hsep, mul_le_mul_of_nonneg_left (le_max_left (Real.sqrt T) C) hq.le,
          mul_le_mul_of_nonneg_left (le_max_right (Real.sqrt T) C) hq.le]
      have margin : C/p + Real.sqrt T/p ≤ 1/q := by
        rw [← add_div, div_le_div_iff₀ hp hq]
        linarith only [hmax]
      have close : |(z i:ℝ)/q| ≤ |u i/p| + |u i/p-(z i:ℝ)/q| := by
        calc
          _ = |u i/p - (u i/p-(z i:ℝ)/q)| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      have harg : C/p ≤ |u i/p-(z i:ℝ)/q| := by
        rw [abs_div, abs_of_pos hq, abs_div, abs_of_pos hp] at close
        linarith only [close, margin, div_le_div_of_nonneg_right comp hp.le,
          div_le_div_of_nonneg_right abs1 hq.le]
      have hsquare := pow_le_pow_left₀ (div_nonneg hC hp.le) harg 2
      rw [sq_abs] at hsquare
      exact hsquare.trans (component_sq_le (fun j => u j/p-(z j:ℝ)/q) i)

  have finiteMean_abs_le {I : Type} [Fintype I] [Nonempty I] {f : I → ℝ} {e : ℝ}
      (h : ∀ i, |f i| ≤ e) : |finiteMean f| ≤ e := by
    have pos : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
    change |(1/(Fintype.card I:ℝ)) * ∑ i, f i| ≤ e
    rw [one_div, ← div_eq_inv_mul, abs_div,abs_of_pos pos, div_le_iff₀ pos]
    calc
      _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i:I, e := Finset.sum_le_sum (fun i _ => h i)
      _ = _ := by simp [mul_comm]

  have finiteMean_close {I : Type} [Fintype I] [Nonempty I] {f : I → ℝ} {a e : ℝ}
      (h : ∀ i, |f i - a| ≤ e) : |finiteMean f - a| ≤ e := by
    have pos : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
    have eq : finiteMean (fun i => f i-a) = finiteMean f-a := by
      simp [finiteMean, Finset.sum_sub_distrib, mul_sub, pos.ne']
    rw [←eq]
    exact finiteMean_abs_le h

  have finiteMean_swap {I J : Type} [Fintype I] [Fintype J] (f : I → J → ℝ) :
      finiteMean (fun i => finiteMean (f i)) = finiteMean (fun j => finiteMean (fun i => f i j)) := by
    simp only [finiteMean, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    ring

  let mixRows {J N : ℕ} (B : Fin J → IMat4) (x : Fin N → ZVec4) (k : Fin (J*N)) : ZVec4 :=
    let ij := finProdFinEquiv.symm k
    B ij.1 *ᵥ x ij.2

  have mix_phase_mean {J N : ℕ} (B : Fin J → IMat4) (x : Fin N → ZVec4) (θ : Vec4) :
      shellMean (mixRows B x) θ =
      finiteMean (fun i => finiteMean (fun j => phase4 (B i *ᵥ x j) θ)) := by
    let f (ij : Fin J × Fin N) := phase4 (B ij.1 *ᵥ x ij.2) θ
    have eq := finProdFinEquiv.symm.sum_comp f
    change (1/(Fintype.card (Fin (J*N)):ℝ)) * (∑ k, f (finProdFinEquiv.symm k)) = _
    rw [eq, Fintype.sum_prod_type]
    simp only [finiteMean,Fintype.card_fin,Nat.cast_mul,← Finset.mul_sum]
    dsimp [f]
    ring

  have phase4_pull (B : IMat4) (z : ZVec4) (θ : Vec4) :
      phase4 (B *ᵥ z) θ = phase4 z (intPull B θ) := by
    unfold phase4
    congr 2
    change (∑ j, ((B *ᵥ z) j:ℝ)*θ j) = ∑ k, (z k:ℝ)*∑ j, (B j k:ℝ)*θ j
    simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

  have mix_pull_mean {J N : ℕ} (B : Fin J → IMat4) (x : Fin N → ZVec4) (θ : Vec4) :
      shellMean (mixRows B x) θ = finiteMean (fun i => shellMean x (intPull (B i) θ)) := by
    rw [mix_phase_mean]
    simp only [shellMean,finiteMean,phase4_pull]

  have phase4_at_local (B : IMat4) (z : ZVec4) (u : Vec4) (m p : ℕ) :
      phase4 (B *ᵥ z) (fun k => u k / ((m:ℝ)*p)) =
        cubaturePhase B m u (fun k => (z k:ℝ)/p) := by
    unfold phase4 cubaturePhase
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
    have factor : (∑ k, (B j k:ℝ)*((z k:ℝ)/p)) = (∑ k, (B j k:ℝ)*(z k:ℝ))/(p:ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [factor]
    ring

  have normalized_row_sq {p : ℕ} (hp : 0 < p) (z : ZVec4)
      (hn : ∑ j, (z j)^2 = (p:ℤ)^2) : sqVec (fun j => (z j:ℝ)/(p:ℝ)) = 1 := by
    have hR : (∑ j, (z j:ℝ)^2) = (p:ℝ)^2 := by exact_mod_cast hn
    simp only [sqVec,div_pow,← Finset.sum_div,hR]
    exact div_self (by positivity)

  have mixed_small_frequency {m p J N : ℕ} (B : Fin J → IMat4) (x : Fin N → ZVec4)
      (hp : 0 < p) (hN : 0 < N) (sphere : integerSphere p x) (u : Vec4) {e : ℝ}
      (cub : ∀ v : Vec4, sqVec v = 1 →
        |finiteMean (fun i => cubaturePhase (B i) m u v) - omega4 (Real.sqrt (sqVec u))| ≤ e) :
      |shellMean (mixRows B x) (fun j => u j/((m*p:ℕ):ℝ))-omega4 (Real.sqrt (sqVec u))| ≤ e := by
    let : NeZero N := ⟨hN.ne'⟩
    rw [mix_phase_mean]
    simp only [Nat.cast_mul,phase4_at_local]
    rw [finiteMean_swap]
    exact finiteMean_close (fun j => cub _ (normalized_row_sq hp (x j) (sphere j)))

  have mixed_integerSphere {J N m p : ℕ} (B : Fin J → IMat4) (x : Fin N → ZVec4)
      (gram : ∀ i, gram4 (B i) m) (sphere : integerSphere p x) :
      integerSphere (m*p) (mixRows B x) := by
    intro k
    let ij := finProdFinEquiv.symm k
    change (∑ j, (((B ij.1) *ᵥ (x ij.2)) j)^2) = _
    rw [integer_row_norm (gram ij.1).1, sphere ij.2, Nat.cast_mul, mul_pow]

  have mixed_arbitrary_minor {J N m p q : ℕ} {C e : ℝ} (B : Fin J → IMat4) (x : Fin N → ZVec4)
      (hm : 0 < m) (hp : 0 < p) (hJ : 0 < J) (hq : 0 < q)
      (gram : ∀ i, gram4 (B i) m) (raw : ∀ θ, gridFar q C p θ → |shellMean x θ| ≤ e)
      (θ : Vec4) (far : gridFar (m^2*q) C (m*p) θ) : |shellMean (mixRows B x) θ| ≤ e := by
    let _ : NeZero J := ⟨Nat.ne_of_gt hJ⟩
    rw [mix_pull_mean]
    apply finiteMean_abs_le
    intro i
    apply raw
    apply grid_pull_transfer hm (gram i).1 (gram i).2 (by exact_mod_cast hq) (by exact_mod_cast hp)
    intro z
    simpa only [Nat.cast_mul, Nat.cast_pow, sqVec, sq4] using far z

  have mixed_intermediate_minor {J N m p q : ℕ} {C T e : ℝ} (B : Fin J → IMat4) (x : Fin N → ZVec4)
      (hm : 0 < m) (hp : 0 < p) (hJ : 0 < J) (hq : 0 < q) (hC : 0 ≤ C)
      (gram : ∀ i, gram4 (B i) m) (raw : ∀ θ, gridFar q C p θ → |shellMean x θ| ≤ e)
      (u : Vec4) (lo : C ≤ Real.sqrt (sqVec u)) (hi : sqVec u ≤ T)
      (sep : 2*(q:ℝ)*max (Real.sqrt T) C ≤ p) :
      |shellMean (mixRows B x) (fun k => u k / ((m*p : ℕ):ℝ))| ≤ e := by
    let _ : NeZero J := ⟨Nat.ne_of_gt hJ⟩
    have mr : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [mix_pull_mean]
    apply finiteMean_abs_le
    intro i
    let v (k : Fin 4) := pull4 (B i) u k / (m:ℝ)
    have norm : sq4 v = sqVec u := calc
      _ = sq4 (pull4 (B i) u)/(m:ℝ)^2 := by simp [sq4, v, div_pow, Finset.sum_div]
      _ = _ := by
        change sq4 (pull4 (B i) u)/(m:ℝ)^2 = sq4 u
        rw [sq4_pull (gram i).2]
        field_simp [mr]
    have freq : intPull (B i) (fun k => u k / ((m*p : ℕ):ℝ)) = fun k => v k / (p:ℝ) := by
      funext k
      simp only [intPull, v, pull4, Nat.cast_mul, ← mul_div_assoc, ← Finset.sum_div, div_div]
    rw [freq]
    apply raw
    apply grid_shell_separation (T := T) hC (by exact_mod_cast hp) (by exact_mod_cast hq) v
    · rwa [norm]
    · rw [norm]
      exact Real.sqrt_le_sqrt hi
    · exact sep

  have smooth_of_minor (raw : MinorShell) (cubature : IntegerCubature)
      (decay : ∀ e : ℝ, 0 < e → ∃ D : ℝ, ∀ t : ℝ, D ≤ t → |omega4 t| ≤ e) :
      SmoothShell := by
    intro e he
    let a := e / 2
    have ha : 0 < a := half_pos he
    obtain ⟨q,C,hq,hC,rawRows⟩ := raw a ha
    obtain ⟨D,hD⟩ := decay a ha
    let K := max (max 1 C) D
    have hKC : C ≤ K := (le_max_right _ _).trans (le_max_left _ _)
    have hKD : D ≤ K := le_max_right _ _
    have hK : 0 < K := hC.trans_le hKC
    obtain ⟨m,J,B,hm,hJ,gram,cub⟩ := cubature (K^2) (sq_pos_of_pos hK) a ha
    refine ⟨m^2*q,C,Nat.mul_pos (pow_pos hm 2) hq,hC,?_⟩
    intro T M
    let threshold := 2*(q:ℝ)*max (Real.sqrt T) C
    obtain ⟨p,N,x,large,hp,hN,sphere,minor⟩ := rawRows (max M threshold)
    have hM : M < (m*p:ℕ) := by
      have grow : (p:ℝ) ≤ (m:ℝ)*p := le_mul_of_one_le_left (Nat.cast_nonneg _)
        (by exact_mod_cast (show 1 ≤ m by omega))
      simpa only [Nat.cast_mul] using ((le_max_left M threshold).trans_lt large).trans_le grow
    have hsep : threshold ≤ p := ((le_max_right M threshold).trans_lt large).le
    refine ⟨m*p,J*N,mixRows B x,hM,Nat.mul_pos hm hp,Nat.mul_pos hJ hN,
      mixed_integerSphere B x gram sphere,?_,?_⟩
    · intro u hu
      by_cases small : sqVec u ≤ K^2
      · exact (mixed_small_frequency B x hp hN sphere u (cub u · small ·)).trans (by dsimp [a]; linarith)
      · have usq : 0 ≤ sqVec u := Finset.sum_nonneg (fun i _ => sq_nonneg _)
        have uk : K ≤ Real.sqrt (sqVec u) := by
          have hl : K^2 ≤ sqVec u := (lt_of_not_ge small).le
          exact Real.le_sqrt_of_sq_le hl
        have hs := mixed_intermediate_minor B x hm hp hJ hq hC.le gram minor u
          (hKC.trans uk) hu hsep
        have hk := hD _ (hKD.trans uk)
        exact (abs_sub _ _).trans (by dsimp [a] at hs hk; linarith only [hs,hk])
    · intro θ far
      exact (mixed_arbitrary_minor B x hm hp hJ hq gram minor θ far).trans (by dsimp [a]; linarith)
  exact engine_from_smooth (smooth_of_minor (minorShell_of_raw minor)
    (integerCubature_of_rational cubature) omega4_decay)

end OMA.DaviesDirectRotation

end

section

-- uses note #477950

/-! The Haar cubature, sphere cosine law, and matrix representation of orthogonal
actions are due to Yu Masumoto (masmt555), open-math-agents PR 115319, revision
123aebd81244864c00781c08a899512abe68793f. Its orbit-law argument is adapted below.
We sample once on the product of a bounded frequency ball with the whole unit sphere,
so the finite list is independent of the particular lattice shell and its radius. -/

open MeasureTheory Matrix Set Filter TopologicalSpace WithLp
open scoped InnerProductSpace

namespace Davies704ShellR2.Child

def sqVec (u : (Fin 4 → ℝ)) : ℝ := ∑ i, (u i)^2

noncomputable def omega4 (r : ℝ) : ℝ :=
  (∫ x in (-1:ℝ)..1, Real.cos (2*Real.pi*r*x) * (1-x^2)^(((4:ℝ)-3)/2)) /
  (∫ x in (-1:ℝ)..1, (1-x^2)^(((4:ℝ)-3)/2))

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev O4 := Matrix.unitaryGroup (Fin 4) ℝ

private noncomputable def matrixOfIsometry : (E4 ≃ₗᵢ[ℝ] E4) ≃* O4 :=
  let h := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 4)).symm
  let e : (E4 →L[ℝ] E4) ≃⋆* Matrix (Fin 4) (Fin 4) ℝ :=
    { h.toAlgEquiv.toRingEquiv.toMulEquiv with map_star' := h.map_star' }
  Unitary.linearIsometryEquiv.symm.trans (Unitary.mapEquiv e).toMulEquiv

private theorem matrixOfIsometry_apply (e : E4 ≃ₗᵢ[ℝ] E4) (x : E4) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixOfIsometry e).val x = e x := by
  let h := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 4)
  change h (h.symm _) x = _
  rw [StarAlgEquiv.apply_symm_apply]
  rfl

private theorem unit_orbit_cosine [MeasurableSpace O4] [BorelSpace O4]
    (μ : Measure O4) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (u v : E4) (hv : ‖v‖ = 1) :
    (∫ A, Real.cos (2*Real.pi*inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) A.val v)) ∂μ) =
      omega4 ‖u‖ := by
  let orbit (A : O4) := Matrix.toEuclideanCLM (𝕜 := ℝ) A.val v
  have hc : Continuous orbit :=
    (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)
  let ν := μ.map orbit
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hc.measurable.aemeasurable
  have hs : ∀ᵐ x ∂ν, ‖x‖=1 := by
    apply (ae_map_iff hc.measurable.aemeasurable (measurableSet_eq_fun (by fun_prop) (by fun_prop))).mpr
    apply ae_of_all
    intro A
    obtain ⟨e,rfl⟩ := matrixOfIsometry.surjective A
    change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) _ v‖ = 1
    rw [matrixOfIsometry_apply, e.norm_map, hv]
  have hi (e : E4 ≃ₗᵢ[ℝ] E4) : MeasurePreserving e ν ν := by
    let H := matrixOfIsometry e
    have eq (A : O4) : e (orbit A) = orbit (H*A) := by
      change e _ = Matrix.toEuclideanCLM (𝕜 := ℝ) (H.val*A.val) v
      rw [map_mul]
      exact (matrixOfIsometry_apply e (orbit A)).symm
    refine ⟨e.continuous.measurable, ?_⟩
    change Measure.map e (Measure.map orbit μ) = Measure.map orbit μ
    rw [Measure.map_map e.continuous.measurable hc.measurable, show e ∘ orbit =
        orbit ∘ (fun A => H*A) from funext eq,
      ← Measure.map_map hc.measurable (by fun_prop), map_mul_left_eq_self]
  have h := Davies704ShellR2.SphereMoment.sphere_cosine_projection (0 : Fin 4) (by decide) ν hs hi
    (2*Real.pi) u
  change (∫ x, Real.cos (2*Real.pi*inner ℝ u x) ∂μ.map orbit) = _ at h
  rw [integral_map hc.measurable.aemeasurable (by fun_prop)] at h
  exact h

/-- One nonempty equal-weight rational orthogonal sample works for every unit direction and
every frequency in the ball, independently of any integer shell. -/
theorem uniform_shell_cubature (T e : ℝ) (_hT : 0 < T) (he : 0 < e) :
    ∃ n : ℕ, 0<n ∧ ∃ O : Fin n → Matrix.unitaryGroup (Fin 4) ℝ,
      (∀ i k j, ∃ q : ℚ, (O i).val k j = (q:ℝ)) ∧
      ∀ u v : Fin 4 → ℝ, sqVec u ≤ T → sqVec v = 1 →
        |(n:ℝ)⁻¹ * ∑ i, Real.cos (2*Real.pi*(∑ k, u k * ((O i).val *ᵥ v) k)) -
          omega4 (Real.sqrt (sqVec u))| ≤ e := by
  classical
  let ball := Metric.closedBall (0 : E4) (Real.sqrt T)
  let sphere := Metric.sphere (0 : E4) 1
  let : CompactSpace ball := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace sphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let P := ball × sphere
  let : CompactSpace P := inferInstanceAs (CompactSpace (ball × sphere))
  letI : MeasurableSpace O4 := borel _
  let : BorelSpace O4 := ⟨rfl⟩
  let K : C(O4 × P,ℝ) := ⟨fun z =>
    Real.cos (2*Real.pi*inner ℝ (z.2.1:E4) (Matrix.toEuclideanCLM (𝕜 := ℝ) z.1.val (z.2.2:E4))), by
      apply Real.continuous_cos.comp
      apply continuous_const.mul
      apply (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).inner
      apply (PiLp.continuous_toLp 2 _).comp
      exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec
        ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))⟩
  obtain ⟨μ,hμ,hprob,hsample⟩ := Davies704ShellR2.Radial.haar_rational_cubature (T:=P) 4
  let : μ.IsHaarMeasure := hμ
  let : IsProbabilityMeasure μ := hprob
  obtain ⟨n,hn,O,hO,hclose⟩ := hsample K e he
  refine ⟨n,hn,O,hO,?_⟩
  intro u v hu hv
  let U : E4 := toLp 2 u
  let V : E4 := toLp 2 v
  have normSq (w : Fin 4 → ℝ) : ‖(toLp 2 w : E4)‖ = Real.sqrt (sqVec w) := by
    dsimp only [sqVec]
    rw [← EuclideanSpace.real_norm_sq_eq (toLp 2 w),Real.sqrt_sq (norm_nonneg _)]
  have hU : U ∈ ball := by
    change dist (toLp 2 u) (0:E4) ≤ Real.sqrt T
    rw [dist_zero_right,normSq]
    exact Real.sqrt_le_sqrt hu
  have hV : ‖V‖=1 := by simpa [V,normSq,hv]
  have hVs : V ∈ sphere := by
    change dist V (0:E4) = 1
    simpa only [dist_zero_right] using hV
  let p : P := (⟨U,hU⟩,⟨V,hVs⟩)
  have hi := unit_orbit_cosine μ U V hV
  have approx := hclose p
  change |(n:ℝ)⁻¹ * (∑ i, Real.cos (2*Real.pi*inner ℝ U (Matrix.toEuclideanCLM (𝕜 := ℝ) (O i).val V))) -
    (∫ A, Real.cos (2*Real.pi*inner ℝ U (Matrix.toEuclideanCLM (𝕜 := ℝ) A.val V)) ∂μ)| < e at approx
  rw [hi] at approx
  have hend (A : O4) : inner ℝ U (Matrix.toEuclideanCLM (𝕜 := ℝ) A.val V) =
      ∑ k, u k * (A.val *ᵥ v) k := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toEuclideanCLM]
    change (A.val *ᵥ v) ⬝ᵥ star u = _
    simp [dotProduct,mul_comm]
  simpa only [hend, U, normSq] using approx.le

end Davies704ShellR2.Child

end

section

-- uses note #477950
/-! # The scalar four-square minor-arc estimate

The target is the scalar minor-arc leaf in the Davies reduction of PR 117056.
Its quaternion shell convention and rotation reduction follow Yu Masumoto
(masmt555), PR 115319, revision 123aebd81244864c00781c08a899512abe68793f.
The four-square enumeration uses Yordan's quaternion formalization, also used
in the Erdős 338 squares proof, PR 12538.
-/

/- The Jacobi shell count below uses Yordan's Tunnell even-twist quaternion recurrence
(3112a07). The original source credits TheWaler's Gauss circle floor formula
and zarnab's Erdős 821 divisor estimate (323fe03). -/

/- Source module ModGaussDefs. -/
section

namespace OMA.DaviesGauss

noncomputable def modGauss (q : ℕ) [NeZero q] (s : ZMod q) : ℂ :=
  ∑ x : ZMod q, ZMod.stdAddChar (s*x^2)

end OMA.DaviesGauss

end

/- Source module KloostermanCRT. -/
section

open Finset

namespace OMA.DaviesKloosterman

noncomputable def unitSum (q : ℕ) [NeZero q] (a b : ZMod q) : ℂ :=
  ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a*(u:ZMod q) + b*((u⁻¹ : (ZMod q)ˣ) : ZMod q))

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Split the cyclic additive character using the same two Bézout coefficients as the CRT. -/
theorem split_character (h : m.Coprime n) (r s : ℤ) (bez : (m:ℤ)*r + (n:ℤ)*s = 1)
    (x : ZMod (m*n)) :
    ZMod.stdAddChar x = ZMod.stdAddChar ((s:ZMod m)*((ZMod.chineseRemainder h) x).1) *
      ZMod.stdAddChar ((r:ZMod n)*((ZMod.chineseRemainder h) x).2) := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  simp only [map_intCast]
  change ZMod.stdAddChar (z : ZMod (m*n)) = ZMod.stdAddChar ((s:ZMod m)*(z:ZMod m)) *
    ZMod.stdAddChar ((r:ZMod n)*(z:ZMod n))
  rw [← Int.cast_mul, ← Int.cast_mul]
  rw [ZMod.stdAddChar_coe z, ZMod.stdAddChar_coe (s*z), ZMod.stdAddChar_coe (r*z),
    ← Complex.exp_add]
  congr 1
  push_cast
  have hb : (m:ℂ)*(r:ℂ)+(n:ℂ)*(s:ℂ)=1 := by exact_mod_cast bez
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp
  linear_combination -(z : ℂ)*hb

/-- Multiplicativity of the unnormalized classical Kloosterman sum for coprime moduli. -/
theorem unitSum_crt (h : m.Coprime n) (r s : ℤ) (bez : (m:ℤ)*r+(n:ℤ)*s=1)
    (a b : ZMod (m*n)) :
    let e := ZMod.chineseRemainder h
    unitSum (m*n) a b = unitSum m ((s:ZMod m)*(e a).1) ((s:ZMod m)*(e b).1) *
      unitSum n ((r:ZMod n)*(e a).2) ((r:ZMod n)*(e b).2) := by
  classical
  let e := ZMod.chineseRemainder h
  let φ : (ZMod (m*n))ˣ ≃* ((ZMod m)ˣ × (ZMod n)ˣ) :=
    (Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
  let f (u : (ZMod m)ˣ) := ZMod.stdAddChar ((s:ZMod m)*(e a).1*(u:ZMod m) +
    (s:ZMod m)*(e b).1*((u⁻¹ : (ZMod m)ˣ) : ZMod m))
  let g (u : (ZMod n)ˣ) := ZMod.stdAddChar ((r:ZMod n)*(e a).2*(u:ZMod n) +
    (r:ZMod n)*(e b).2*((u⁻¹ : (ZMod n)ˣ) : ZMod n))
  change _ = (∑ u,f u)*(∑ u,g u)
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type (fun v : (ZMod m)ˣ × (ZMod n)ˣ => f v.1*g v.2)]
  apply Fintype.sum_equiv φ.toEquiv
  intro u
  rw [split_character h r s bez]
  change _ = f ((φ u).1)*g ((φ u).2)
  have f1 : (((φ u).1 : (ZMod m)ˣ) : ZMod m) = (e (u : ZMod (m*n))).1 := rfl
  have f2 : (((φ u).2 : (ZMod n)ˣ) : ZMod n) = (e (u : ZMod (m*n))).2 := rfl
  have g1 : ((((φ u).1)⁻¹ : (ZMod m)ˣ) : ZMod m) = (e ((u⁻¹ : (ZMod (m*n))ˣ) : ZMod (m*n))).1 := rfl
  have g2 : ((((φ u).2)⁻¹ : (ZMod n)ˣ) : ZMod n) = (e ((u⁻¹ : (ZMod (m*n))ˣ) : ZMod (m*n))).2 := rfl
  simp only [f,g,f1,f2,g1,g2,e,map_add,map_mul,Prod.fst_add,Prod.snd_add,Prod.fst_mul,
    Prod.snd_mul,mul_add,mul_assoc]

end OMA.DaviesKloosterman

end

/- Source module HyperbolaEnergy. -/
section

namespace DaviesKloosterman

open Finset

variable {K : Type*} [Field K]

theorem same_pair_of_reciprocal_sums {a b c d : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hs : a + b = c + d) (hrec : a⁻¹ + b⁻¹ = c⁻¹ + d⁻¹) (hn : a + b ≠ 0) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have cross : (a+b)*(c*d) = (c+d)*(a*b) := by
    field_simp [ha, hb, hc, hd] at hrec
    linear_combination hrec
  rw [← hs] at cross
  have prod : c*d = a*b := mul_left_cancel₀ hn cross
  have roots : (a-c)*(a-d) = 0 := by linear_combination a*hs + prod
  rcases mul_eq_zero.mp roots with hit | hit
  · left
    exact ⟨sub_eq_zero.mp hit, by linear_combination hs - hit⟩
  · right
    exact ⟨sub_eq_zero.mp hit, by linear_combination hs - hit⟩

/-- A zero-sum family, a diagonal family, and a transposed family bound the energy. -/
theorem energy_le_three_sq {G : Type*} [AddGroup G] [DecidableEq G] (S : Finset G)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a+b=c+d →
      (b = -a ∧ d = -c) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :
    S.addEnergy S ≤ 3 * S.card ^ 2 := by
  let P := S ×ˢ S
  let D := P.image (fun ab => ((ab.1, ab.1), (ab.2, ab.2)))
  let T := P.image (fun ab => ((ab.1, ab.2), (ab.2, ab.1)))
  let Z := P.image (fun ac => (ac, (-ac.1, -ac.2)))
  have incl : ((P ×ˢ P).filter fun x => x.1.1 + x.2.1 = x.1.2 + x.2.2) ⊆ (D ∪ T) ∪ Z := by
    rintro ⟨⟨a,c⟩,b,d⟩ hx
    simp only [P, mem_filter, mem_product] at hx
    rcases hx with ⟨⟨⟨ha, hc⟩, hb, hd⟩, heq⟩
    simp only [mem_union]
    rcases h a ha b hb c hc d hd heq with ⟨rfl, rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inr (mem_image.mpr ⟨(a,c), mem_product.mpr ⟨ha,hc⟩, rfl⟩)
    · exact Or.inl (Or.inl (mem_image.mpr ⟨(_, _), mem_product.mpr ⟨ha,hb⟩, rfl⟩))
    · exact Or.inl (Or.inr (mem_image.mpr ⟨(_, _), mem_product.mpr ⟨ha,hb⟩, rfl⟩))
  have hd : D.card ≤ P.card := card_image_le
  have ht : T.card ≤ P.card := card_image_le
  have hz : Z.card ≤ P.card := card_image_le
  have hP : P.card = S.card^2 := by simp [P, pow_two]
  have h1 := card_union_le D T
  have h2 := card_union_le (D ∪ T) Z
  change ((P ×ˢ P).filter fun x => x.1.1 + x.2.1 = x.1.2 + x.2.2).card ≤ _
  exact (card_le_card incl).trans (by omega)

def point (x : K) : K × K := (x, x⁻¹)

theorem point_neg (x : K) : point (-x) = -point x := by simp [point]

def hyperbola (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Finset (K × K) :=
  univ.image (fun x : Kˣ => point (x : K))

theorem hyperbola_card [Fintype K] [DecidableEq K] : (hyperbola K).card = Fintype.card Kˣ := by
  classical
  change (univ.image (fun x : Kˣ => point (x : K))).card = _
  rw [card_image_of_injective]
  · simp
  · intro x y hxy
    exact Units.ext (congrArg Prod.fst hxy)

theorem hyperbola_addEnergy_le [Fintype K] [DecidableEq K] :
    (hyperbola K).addEnergy (hyperbola K) ≤ 3 * (Fintype.card Kˣ)^2 := by
  classical
  rw [← hyperbola_card]
  apply energy_le_three_sq
  rintro _ ha _ hb _ hc _ hd eq
  obtain ⟨a, _, rfl⟩ := mem_image.mp ha
  obtain ⟨b, _, rfl⟩ := mem_image.mp hb
  obtain ⟨c, _, rfl⟩ := mem_image.mp hc
  obtain ⟨d, _, rfl⟩ := mem_image.mp hd
  have hs : (a : K) + b = c + d := congrArg Prod.fst eq
  have hr : (a : K)⁻¹ + (b : K)⁻¹ = (c : K)⁻¹ + (d : K)⁻¹ := congrArg Prod.snd eq
  by_cases zero : (a : K) + b = 0
  · have zero' := hs.symm.trans zero
    obtain h₁ : (b : K) = -(a : K) := by linear_combination zero
    obtain h₂ : (d : K) = -(c : K) := by linear_combination zero'
    exact Or.inl ⟨(congrArg point h₁).trans (point_neg _), (congrArg point h₂).trans (point_neg _)⟩
  · rcases same_pair_of_reciprocal_sums a.ne_zero b.ne_zero c.ne_zero d.ne_zero hs hr zero with
      ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inr (Or.inl ⟨congrArg point h₁, congrArg point h₂⟩)
    · exact Or.inr (Or.inr ⟨congrArg point h₁, congrArg point h₂⟩)

end DaviesKloosterman

end

/- Source module FourierEnergy. -/
section

open Finset ComplexConjugate

namespace OMA.DaviesKloosterman

variable {p : ℕ} [NeZero p]

noncomputable def char (a x : ZMod p × ZMod p) : ℂ :=
  ZMod.stdAddChar (x.1*a.1+x.2*a.2)

noncomputable def fourierSum (s : Finset (ZMod p × ZMod p)) (a : ZMod p × ZMod p) : ℂ :=
  ∑ x ∈ s, char a x

private theorem char_add (a x y : ZMod p × ZMod p) :
    char a (x+y) = char a x * char a y := by
  unfold char
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp [add_mul]
  ring

private theorem char_neg (a x : ZMod p × ZMod p) : char a (-x) = conj (char a x) := by
  unfold char
  simp only [Prod.fst_neg, Prod.snd_neg, neg_mul, ← neg_add, ZMod.stdAddChar_apply,
    AddChar.map_neg_eq_inv]
  exact Circle.coe_inv_eq_conj _

private theorem orthogonality (x : ZMod p × ZMod p) :
    ∑ a : ZMod p × ZMod p, char a x = if x=0 then (p:ℂ)^2 else 0 := by
  have single (t : ZMod p) : ∑ a : ZMod p, ZMod.stdAddChar (t*a) =
      if t=0 then (p:ℂ) else 0 := by
    split_ifs with h
    · simp [h]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)
  rw [Fintype.sum_prod_type]
  simp only [char, AddChar.map_add_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, single]
  rcases x with ⟨x,y⟩
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx,hy,Prod.ext_iff,pow_two]

private theorem pair_product {I J : Type*} (s : Finset I) (t : Finset J)
    (f : I → ℂ) (g : J → ℂ) :
    ∑ z ∈ s ×ˢ t, f z.1*g z.2 = (∑ i ∈ s,f i)*(∑ j ∈ t,g j) := by
  rw [Finset.sum_product, Finset.sum_mul_sum]

/-- Fourth moment of the unnormalized Fourier transform of a planar set. -/
theorem fourth_moment_energy (s : Finset (ZMod p × ZMod p)) :
    ∑ a : ZMod p × ZMod p, ‖fourierSum s a‖ ^ 4 = (p:ℝ)^2 * s.addEnergy s := by
  classical
  let pairs := s ×ˢ s
  let quad := pairs ×ˢ pairs
  let diff (z : ((ZMod p × ZMod p) × (ZMod p × ZMod p)) ×
      ((ZMod p × ZMod p) × (ZMod p × ZMod p))) := z.1.1 + z.2.1 - (z.1.2 + z.2.2)
  have localMoment (a : ZMod p × ZMod p) : (‖fourierSum s a‖:ℂ)^4 =
      ∑ z ∈ quad, char a (diff z) := by
    have pc := pair_product s s (char a) (fun x => conj (char a x))
    change ∑ z ∈ pairs, char a z.1 * conj (char a z.2) = _ at pc
    have dc := pair_product pairs pairs (fun z => char a z.1 * conj (char a z.2))
       (fun z => char a z.1 * conj (char a z.2))
    rw [pc, ← map_sum] at dc
    change ∑ z ∈ quad, _ = (fourierSum s a * conj (fourierSum s a)) *
      (fourierSum s a * conj (fourierSum s a)) at dc
    simp only [Complex.mul_conj'] at dc
    calc
      _ = (‖fourierSum s a‖:ℂ)^2 * (‖fourierSum s a‖:ℂ)^2 := by ring
      _ = _ := dc.symm.trans <| Finset.sum_congr rfl (fun z _ => by
        simp only [diff, sub_eq_add_neg, char_add, char_neg, map_mul]
        ring)
  apply Complex.ofReal_injective
  push_cast
  simp_rw [localMoment]
  rw [Finset.sum_comm]
  simp only [orthogonality]
  have hcount : s.addEnergy s = (quad.filter fun z => diff z=0).card := by
    unfold Finset.addEnergy
    simp only [diff,sub_eq_zero,quad,pairs]
  rw [hcount, ← Finset.sum_filter]
  simp [mul_comm]

end OMA.DaviesKloosterman

end

/- Source module HyperbolaOrbit. -/
section

namespace OMA.DaviesKloosterman

open Finset
open _root_.DaviesKloosterman

variable {p : ℕ} [Fact p.Prime]

def frequencyOrbit (a : ZMod p × ZMod p) (t : (ZMod p)ˣ) : ZMod p × ZMod p :=
  (a.1 * (t : ZMod p), a.2 * ((t⁻¹ : (ZMod p)ˣ) : ZMod p))

theorem frequencyOrbit_injective {a : ZMod p × ZMod p} (ha : a ≠ 0) :
    Function.Injective (frequencyOrbit a) := by
  intro u v huv
  by_cases h : a.1 = 0
  · have hn : a.2 ≠ 0 := fun hz => ha (Prod.ext h hz)
    have e : ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = ((v⁻¹ : (ZMod p)ˣ) : ZMod p) :=
      mul_left_cancel₀ hn (congrArg Prod.snd huv)
    exact inv_injective (Units.ext e)
  · exact Units.ext (mul_left_cancel₀ h (congrArg Prod.fst huv))

theorem hyperbola_sum_units (a : ZMod p × ZMod p) :
    fourierSum (hyperbola (ZMod p)) a =
      ∑ u : (ZMod p)ˣ, char a (point (u : ZMod p)) := by
  unfold fourierSum hyperbola
  apply Finset.sum_image
  intro u _ v _ eq
  exact Units.ext (congrArg Prod.fst eq)

theorem fourierSum_frequencyOrbit (a : ZMod p × ZMod p) (t : (ZMod p)ˣ) :
    fourierSum (hyperbola (ZMod p)) (frequencyOrbit a t) =
      fourierSum (hyperbola (ZMod p)) a := by
  rw [hyperbola_sum_units, hyperbola_sum_units]
  calc
    _ = ∑ u : (ZMod p)ˣ, char a (point (((t * u : (ZMod p)ˣ)) : ZMod p)) := by
      apply sum_congr rfl
      intro u _
      unfold char point frequencyOrbit
      congr 1
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_rev]
      ring
    _ = _ := Equiv.sum_comp (Equiv.mulLeft t) (fun u : (ZMod p)ˣ => char a (point (u : ZMod p)))

theorem hyperbola_orbit_moment {a : ZMod p × ZMod p} (ha : a ≠ 0) :
    (Fintype.card (ZMod p)ˣ : ℝ) * ‖fourierSum (hyperbola (ZMod p)) a‖ ^ 4 ≤
      ∑ b : ZMod p × ZMod p, ‖fourierSum (hyperbola (ZMod p)) b‖ ^ 4 := by
  let O := Finset.univ.image (frequencyOrbit a)
  let F := fun b : ZMod p × ZMod p => ‖fourierSum (hyperbola (ZMod p)) b‖ ^ 4
  calc
    _ = ∑ b ∈ O, F b := by
      rw [Finset.sum_image (fun u _ v _ huv => frequencyOrbit_injective ha huv)]
      simp [F, fourierSum_frequencyOrbit]
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun b => by dsimp [F]; positivity)

theorem hyperbola_fourier_fourth_bound {a : ZMod p × ZMod p} (ha : a ≠ 0) :
    ‖fourierSum (hyperbola (ZMod p)) a‖ ^ 4 ≤ 3 * (p : ℝ) ^ 3 := by
  have bound := hyperbola_orbit_moment ha
  rw [fourth_moment_energy] at bound
  have energy : ((hyperbola (ZMod p)).addEnergy (hyperbola (ZMod p)) : ℝ) ≤
      3 * (Fintype.card (ZMod p)ˣ : ℝ)^2 := by exact_mod_cast hyperbola_addEnergy_le (K := ZMod p)
  have strong := bound.trans (mul_le_mul_of_nonneg_left energy (sq_nonneg _))
  have hpos : (0 : ℝ) < Fintype.card (ZMod p)ˣ := by exact_mod_cast Fintype.card_pos
  have hp : (Fintype.card (ZMod p)ˣ : ℝ) ≤ p := by
    exact_mod_cast (ZMod.card_units p ▸ Nat.sub_le p 1)
  apply (mul_le_mul_iff_right₀ hpos).mp
  calc
    _ ≤ _ := strong
    _ = (Fintype.card (ZMod p)ˣ : ℝ) * (3 * (p:ℝ)^2 * Fintype.card (ZMod p)ˣ) := by ring
    _ ≤ (Fintype.card (ZMod p)ˣ : ℝ) * (3 * (p:ℝ)^2 * p) := by gcongr
    _ = _ := by ring

/-- The elementary three-quarter-power estimate in the unnormalized character convention. -/
theorem kloosterman_three_quarters {a b : ZMod p} (hab : (a,b) ≠ (0,0)) :
    ‖∑ u : (ZMod p)ˣ, ZMod.stdAddChar ((u : ZMod p)*a + (u : ZMod p)⁻¹*b)‖ ≤
      (3 : ℝ)^(1/4 : ℝ) * (p : ℝ)^(3/4 : ℝ) := by
  have h := hyperbola_fourier_fourth_bound hab
  rw [hyperbola_sum_units] at h
  let X : ℝ := ‖∑ u : (ZMod p)ˣ, ZMod.stdAddChar ((u : ZMod p)*a + (u : ZMod p)⁻¹*b)‖
  change X^4 ≤ 3*(p:ℝ)^3 at h
  have hX : 0 ≤ X := norm_nonneg _
  change X ≤ _
  calc
    X = (X^4)^(1/4 : ℝ) := by
      rw [← Real.rpow_natCast X 4, ← Real.rpow_mul hX]
      norm_num
    _ ≤ (3*(p:ℝ)^3)^(1/4 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (p:ℝ) 3,
        ← Real.rpow_mul (by positivity : (0:ℝ) ≤ p)]
      norm_num

end OMA.DaviesKloosterman

end

/- Source module KloostermanModuli. -/
section

namespace OMA.DaviesKloosterman

/-- A bound uniform in the two coefficients, for a unit first coefficient. -/
def ModulusBound (q : ℕ) (T : ℝ) : Prop := ∀ [NeZero q], ∀ a b : ZMod q,
  IsUnit a → ‖unitSum q a b‖ ≤ T

theorem bound_prime {p : ℕ} (hp : p.Prime) :
    ModulusBound p ((3:ℝ)^(1/4:ℝ)*(p:ℝ)^(3/4:ℝ)) := by
  let : Fact p.Prime := ⟨hp⟩
  intro _ a b ha
  have hab : (a,b) ≠ (0,0) := fun h => ha.ne_zero (congrArg Prod.fst h)
  simpa only [unitSum, Units.val_inv_eq_inv_val, mul_comm a, mul_comm b] using
    kloosterman_three_quarters hab

theorem bound_one : ModulusBound 1 1 := by
  intro _ a b _
  simp [unitSum, Subsingleton.elim a 0, Subsingleton.elim b 0]

theorem bound_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (cop : m.Coprime n)
    {A B : ℝ} (hA : ModulusBound m A) (hB : ModulusBound n B) : ModulusBound (m*n) (A*B) := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero n := ⟨hn.ne'⟩
  intro _ a b ha
  let r := m.gcdA n
  let s := m.gcdB n
  have bez : (m:ℤ)*r+(n:ℤ)*s=1 := by
    rw [← Nat.gcd_eq_gcd_ab, cop.gcd_eq_one]
    rfl
  have sm : IsUnit (s:ZMod m) := by
    have eq := congrArg (Int.castRingHom (ZMod m)) bez
    have inv : (n:ZMod m)*(s:ZMod m)=1 := by simpa using eq
    exact (IsUnit.mul_iff.mp (inv ▸ isUnit_one)).2
  have rn : IsUnit (r:ZMod n) := by
    have eq := congrArg (Int.castRingHom (ZMod n)) bez
    have inv : (m:ZMod n)*(r:ZMod n)=1 := by simpa using eq
    exact (IsUnit.mul_iff.mp (inv ▸ isUnit_one)).2
  let e := ZMod.chineseRemainder cop
  have im : IsUnit (e a) := ha.map e.toMonoidHom
  have left : IsUnit (e a).1 := im.map (MonoidHom.fst _ _)
  have right : IsUnit (e a).2 := im.map (MonoidHom.snd _ _)
  rw [unitSum_crt cop r s bez, norm_mul]
  exact mul_le_mul (hA _ _ (sm.mul left)) (hB _ _ (rn.mul right)) (norm_nonneg _)
    ((norm_nonneg _).trans (hA _ 0 (sm.mul left)))

/-- A nonnegative multiplicative majorant needs checking only on prime powers. -/
theorem bound_from_prime_powers (F : ℕ → ℝ) (h1 : 1 ≤ F 1)
    (hcop : ∀ a b : ℕ, 1 < a → 1 < b → a.Coprime b → F a * F b ≤ F (a*b))
    (localBound : ∀ p k : ℕ, p.Prime → 0 < k → ModulusBound (p^k) (F (p^k))) :
    ∀ q : ℕ, ModulusBound q (F q) := by
  refine Nat.recOnPosPrimePosCoprime (motive := fun q => ModulusBound q (F q)) localBound ?_ ?_ ?_
  · intro inst
    exact (inst.out rfl).elim
  · intro _ a b ha
    exact (bound_one a b ha).trans h1
  · intro a b ha hb h ia ib inst x y hx
    have m := bound_coprime (by omega : 0 < a) (by omega : 0 < b) h ia ib
    exact (m x y hx).trans (hcop a b ha hb h)

end OMA.DaviesKloosterman

end

/- Source module OddMultiplier. -/
section

namespace OMA.DaviesGauss

open Finset
open OMA.DaviesKloosterman

variable {q : ℕ} [NeZero q]

/-- The inverse of 2 at an odd modulus, including modulus 1. -/
def modHalf (h : Odd q) : ZMod q := ↑((ZMod.unitOfCoprime 2 h.coprime_two_left)⁻¹)

omit [NeZero q] in
lemma two_mul_modHalf (h : Odd q) : 2 * modHalf h = 1 := by
  exact (ZMod.unitOfCoprime 2 h.coprime_two_left).val_inv

noncomputable def modComplete (q : ℕ) [NeZero q] (s b : ZMod q) : ℂ :=
  ∑ x : ZMod q, ZMod.stdAddChar (s*x^2 + b*x)

theorem modComplete_translate (h : Odd q) (s : (ZMod q)ˣ) (b : ZMod q) :
    modComplete q s b =
      ZMod.stdAddChar (-(b^2 * (modHalf h)^2 * (↑(s⁻¹) : ZMod q))) * modGauss q s := by
  let t := b * modHalf h * (↑(s⁻¹) : ZMod q)
  have inverse : (s : ZMod q) * (↑(s⁻¹) : ZMod q) = 1 := s.val_inv
  have linear : 2*(s : ZMod q)*t=b := by
    calc
      _ = b*(2*modHalf h)*((s : ZMod q)*↑(s⁻¹)) := by dsimp [t]; ring
      _ = _ := by rw [two_mul_modHalf h, inverse, mul_one, mul_one]
  have constant : (s : ZMod q)*t^2 = b^2*(modHalf h)^2*↑(s⁻¹) := by
    calc
      _ = (b^2*(modHalf h)^2*↑(s⁻¹))*((s : ZMod q)*↑(s⁻¹)) := by dsimp [t]; ring
      _ = _ := by rw [inverse, mul_one]
  have phase (x : ZMod q) : (s : ZMod q)*x^2 + b*x =
      -(b^2*(modHalf h)^2*↑(s⁻¹)) + (s : ZMod q)*(x+t)^2 := by
    calc
      _ = (s : ZMod q)*x^2+(2*(s : ZMod q)*t)*x := by rw [linear]
      _ = -((s : ZMod q)*t^2) + (s : ZMod q)*(x+t)^2 := by ring
      _ = _ := by rw [constant]
  simp only [modComplete, modGauss, phase, AddChar.map_add_eq_mul, ← mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.addRight t) (fun x : ZMod q => ZMod.stdAddChar ((s : ZMod q)*x^2))

def modDual (h : Odd q) (b : Fin 4 → ZMod q) : ZMod q :=
  -(∑ i, b i ^ 2) * (modHalf h)^2

noncomputable def modMultiplier (q : ℕ) [NeZero q] (n : ZMod q) (b : Fin 4 → ZMod q) : ℂ :=
  ∑ s : (ZMod q)ˣ, ZMod.stdAddChar (-(s : ZMod q)*n) * ∏ i : Fin 4, modComplete q s (b i)

theorem modComplete_product (h : Odd q)
    (fourth : ∀ s : (ZMod q)ˣ, (modGauss q s)^4 = (q:ℂ)^2)
    (s : (ZMod q)ˣ) (b : Fin 4 → ZMod q) :
    ∏ i : Fin 4, modComplete q s (b i) =
      (q:ℂ)^2 * ZMod.stdAddChar (modDual h b * (↑(s⁻¹):ZMod q)) := by
  simp_rw [modComplete_translate h s]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, fourth s]
  rw [mul_comm]
  congr 1
  rw [Fin.prod_univ_four, modDual, Fin.sum_univ_four]
  simp only [← AddChar.map_add_eq_mul]
  congr 1
  ring

end OMA.DaviesGauss

end

/- Source module StationaryPhase. -/
section

namespace OMA.KloostermanPower

open Finset

variable {R : Type*} [CommRing R]

def phase (a b : R) (u : Rˣ) : R := a*(u : R) + b*((u⁻¹ : Rˣ) : R)

noncomputable def kloosterman [Fintype Rˣ] (ψ : AddChar R ℂ) (a b : R) : ℂ :=
  ∑ u : Rˣ, ψ (phase a b u)

private def nilpotentUnit (t : R) (ht : t^2=0) (y : R) : Rˣ where
  val := 1+t*y
  inv := 1-t*y
  val_inv := by linear_combination -y^2*ht
  inv_val := by linear_combination -y^2*ht

private theorem shift_phase (a b t y : R) (ht : t^2=0) (u : Rˣ) :
    phase a b (u*nilpotentUnit t ht y) =
      phase a b u + y*(t*(a*(u : R)-b*((u⁻¹ : Rˣ) : R))) := by
  change a*((u : R)*(1+t*y)) + b*((1-t*y)*((u⁻¹ : Rˣ) : R)) = _
  unfold phase
  ring

private theorem stationary_equiv (t a b : R) (u : Rˣ) :
    t*(a*(u : R)-b*((u⁻¹ : Rˣ) : R))=0 ↔ t*(a*(u : R)^2-b)=0 := by
  have same : t*(a*(u : R)-b*((u⁻¹ : Rˣ) : R))*(u : R) = t*(a*(u : R)^2-b) := by
    calc
      _ = t*(a*(u : R)^2 - b*(((u⁻¹ : Rˣ) : R)*(u : R))) := by ring
      _ = _ := by simp
  rw [← same, u.mul_left_eq_zero]

/-- Multiplying a unit by `1+t*y` for square-zero `t` kills every
nonstationary residue exactly. This needs primitivity of the additive character. -/
theorem stationary_phase [Fintype R] [Fintype Rˣ] [DecidableEq R] (ψ : AddChar R ℂ)
    (hψ : ψ.IsPrimitive) (a b t : R) (ht : t^2=0) :
    kloosterman ψ a b =
      ∑ u ∈ univ.filter (fun u : Rˣ => t*(a*(u : R)^2-b)=0), ψ (phase a b u) := by
  classical
  let f (u : Rˣ) := ψ (phase a b u)
  let D (u : Rˣ) := t*(a*(u : R)-b*((u⁻¹ : Rˣ) : R))
  let N : ℂ := Fintype.card R
  have hN : N ≠ 0 := by dsimp [N]; exact_mod_cast (Fintype.card_ne_zero : Fintype.card R ≠ 0)
  have each (y : R) : (∑ u : Rˣ, f u*ψ (y*D u)) = kloosterman ψ a b := by
    calc
      _ = ∑ u : Rˣ, f (u*nilpotentUnit t ht y) := by
        apply sum_congr rfl
        intro u _
        simp [f, D, shift_phase, AddChar.map_add_eq_mul]
      _ = _ := Equiv.sum_comp (Equiv.mulRight (nilpotentUnit t ht y)) f
  have orth (u : Rˣ) : ∑ y : R, ψ (y*D u) = if D u=0 then N else 0 := by
    rw [AddChar.sum_mulShift _ hψ]
    split_ifs <;> simp [N]
  apply mul_left_cancel₀ hN
  calc
    N*kloosterman ψ a b = ∑ y : R, ∑ u : Rˣ, f u*ψ (y*D u) := by simp [each, N, nsmul_eq_mul]
    _ = ∑ u : Rˣ, f u*(∑ y : R, ψ (y*D u)) := by rw [sum_comm]; simp_rw [mul_sum]
    _ = N*(∑ u ∈ univ.filter (fun u : Rˣ => t*(a*(u : R)^2-b)=0), ψ (phase a b u)) := by
      rw [sum_filter, mul_sum]
      apply sum_congr rfl
      intro u _
      rw [orth u]
      by_cases h : D u=0
      · simp [h,(stationary_equiv t a b u).mp h, f, mul_comm]
      · have hn : t*(a*(u : R)^2-b) ≠ 0 := fun hz => h ((stationary_equiv t a b u).mpr hz)
        simp [h,hn]

end OMA.KloostermanPower

end

/- Source module ZModStationary. -/
section

namespace OMA.KloostermanPower

open Finset

def reduce (H L : ℕ) : ZMod (H*L) →+* ZMod L := ZMod.castHom (dvd_mul_left L H) _

theorem annihilator_iff (H L : ℕ) [NeZero H] [NeZero L] (x : ZMod (H*L)) :
    (H : ZMod (H*L))*x=0 ↔ reduce H L x=0 := by
  obtain ⟨k,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, map_natCast, ZMod.natCast_eq_zero_iff]
  exact Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero (NeZero.ne H))

noncomputable def unitRoots (L : ℕ) [NeZero L] (a b : ZMod L) : Finset (ZMod L) :=
  by classical exact univ.filter (fun x => IsUnit x ∧ a*x^2=b)

noncomputable def stationaryUnits (H L : ℕ) [NeZero H] [NeZero L] (a b : ZMod (H*L)) :
    Finset (ZMod (H*L))ˣ :=
  by classical exact univ.filter (fun u : (ZMod (H*L))ˣ => (H : ZMod (H*L))*(a*(u : ZMod (H*L))^2-b)=0)

theorem stationary_units_card (H L : ℕ) [NeZero H] [NeZero L] (a b : ZMod (H*L)) :
    (stationaryUnits H L a b).card ≤ (unitRoots L (reduce H L a) (reduce H L b)).card*H := by
  classical
  let D := reduce H L
  let T := unitRoots L (D a) (D b)
  let S := stationaryUnits H L a b
  have hL := Nat.pos_of_ne_zero (NeZero.ne L)
  have inT (u : S) : D (u.val : ZMod (H*L)) ∈ T := by
    obtain h := (mem_filter.mp u.property).2
    have red := (annihilator_iff H L _).mp h
    simp only [map_sub, map_mul, map_pow, sub_eq_zero] at red
    exact mem_filter.mpr ⟨mem_univ _, u.val.isUnit.map D, red⟩
  let f (u : S) : T × Fin H :=
    (⟨D (u.val : ZMod (H*L)), inT u⟩,
      ⟨(u.val : ZMod (H*L)).val/L,(Nat.div_lt_iff_lt_mul hL).mpr (ZMod.val_lt _)⟩)
  have f_inj : Function.Injective f := by
    intro u v h
    have hc : D (u.val : ZMod (H*L)) = D (v.val : ZMod (H*L)) := congrArg (fun z : T × Fin H => z.1.val) h
    have hd : (u.val : ZMod (H*L)).val/L = (v.val : ZMod (H*L)).val/L :=
      congrArg (fun z : T × Fin H => z.2.val) h
    have comp (x : ZMod (H*L)) : (D x).val = x.val % L := by
      calc
        _ = (D (x.val : ZMod (H*L))).val := by rw [ZMod.natCast_zmod_val]
        _ = _ := by rw [map_natCast, ZMod.val_natCast]
    have hr := congrArg ZMod.val hc
    rw [comp, comp] at hr
    apply Subtype.ext
    apply Units.ext
    apply ZMod.val_injective
    calc
      _ = (u.val : ZMod (H*L)).val%L + L*((u.val : ZMod (H*L)).val/L) := (Nat.mod_add_div _ _).symm
      _ = (v.val : ZMod (H*L)).val%L + L*((v.val : ZMod (H*L)).val/L) := by rw [hr,hd]
      _ = _ := Nat.mod_add_div _ _
  simpa [S,T,D] using Fintype.card_le_of_injective f f_inj

/-- Square-zero stationary phase over the composite modulus `H*L`, with exactly
`H` possible lifts per stationary residue modulo `L`. -/
theorem norm_kloosterman_le_roots (H L : ℕ) [NeZero H] [NeZero L] (div : L ∣ H)
    (a b : ZMod (H*L)) :
    ‖kloosterman ZMod.stdAddChar a b‖ ≤ (unitRoots L (reduce H L a) (reduce H L b)).card*(H : ℝ) := by
  classical
  have nil : (H : ZMod (H*L))^2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, pow_two]
    exact Nat.mul_dvd_mul_left _ div
  rw [stationary_phase _ (ZMod.isPrimitive_stdAddChar _) a b (H : ZMod (H*L)) nil]
  let S := stationaryUnits H L a b
  change ‖∑ u ∈ S, ZMod.stdAddChar (phase a b u)‖ ≤ _
  calc
    _ ≤ ∑ u ∈ S, ‖ZMod.stdAddChar (phase a b u)‖ := norm_sum_le _ _
    _ = (S.card : ℝ) := by simp [ZMod.stdAddChar_apply, Circle.norm_coe]
    _ ≤ _ := by exact_mod_cast stationary_units_card H L a b

end OMA.KloostermanPower

end

/- Source module OddPowerBound. -/
section

namespace OMA.KloostermanPower

open Finset

private theorem units_mod_prime {p l : ℕ} [Fact p.Prime] (hl : 0 < l) (x : ZMod (p^l)) :
    IsUnit x ↔ ZMod.castHom (dvd_pow_self p hl.ne') (ZMod p) x ≠ 0 := by
  obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hl, Nat.coprime_comm,
    (Fact.out : p.Prime).coprime_iff_not_dvd, map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]

private theorem squares_eq {p l : ℕ} [Fact p.Prime] (hodd : 2 < p) (hl : 0 < l)
    {x y : ZMod (p^l)} (hx : IsUnit x) (hxy : x^2=y^2) : x=y ∨ x = -y := by
  let D := ZMod.castHom (dvd_pow_self p hl.ne') (ZMod p)
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => hodd.not_ge (Nat.le_of_dvd (by decide) h)
  have units : IsUnit (x-y) ∨ IsUnit (x+y) := by
    by_contra! hn
    have hm : D (x-y)=0 := by by_contra hz; exact hn.1 ((units_mod_prime hl _).mpr hz)
    have hp : D (x+y)=0 := by by_contra hz; exact hn.2 ((units_mod_prime hl _).mpr hz)
    have dx : D x ≠ 0 := (units_mod_prime hl _).mp hx
    apply mul_ne_zero h2 dx
    calc
      2*D x = D (x-y)+D (x+y) := by rw [map_sub, map_add]; ring
      _ = 0 := by rw [hm,hp,add_zero]
  have prod : (x-y)*(x+y)=0 := by linear_combination hxy
  rcases units with hm|hp
  · exact Or.inr (eq_neg_of_add_eq_zero_left (hm.mul_right_eq_zero.mp prod))
  · exact Or.inl (sub_eq_zero.mp (hp.mul_left_eq_zero.mp prod))

/-- A stationary unit residue has at most its two square roots at an odd prime power. -/
theorem unitRoots_card_le_two {p l : ℕ} [Fact p.Prime] (hodd : 2 < p) (hl : 0 < l)
    {a b : ZMod (p^l)} (ha : IsUnit a) : (unitRoots (p^l) a b).card ≤ 2 := by
  classical
  let S := unitRoots (p^l) a b
  by_cases h : S.Nonempty
  · obtain ⟨y,hy⟩ := h
    have sub : S ⊆ {y,-y} := by
      intro x hx
      obtain ⟨hux,hex⟩ := (mem_filter.mp hx).2
      have hey := (mem_filter.mp hy).2.2
      have sq : x^2=y^2 := ha.mul_right_inj.mp (hex.trans hey.symm)
      simpa using squares_eq hodd hl hux sq
    exact (card_le_card sub).trans (by simpa using (card_insert_le y ({-y} : Finset (ZMod (p^l)))))
  · change S.card ≤ 2
    simp [not_nonempty_iff_eq_empty.mp h]

/-- The elementary stationary-phase bound at an odd prime power. Choosing
`l=floor(r/2)`, `h=ceil(r/2)` gives `2*p^ceil(r/2)` for every `r ≥ 2`. -/
theorem odd_power_bound (p h l : ℕ) [Fact p.Prime] (hodd : 2 < p) (hl : 0 < l) (hle : l ≤ h)
    (a b : ZMod (p^h*p^l)) (ha : IsUnit a) :
    ‖kloosterman ZMod.stdAddChar a b‖ ≤ 2*(p : ℝ)^h := by
  have bound := norm_kloosterman_le_roots (p^h) (p^l) (pow_dvd_pow p hle) a b
  have n := unitRoots_card_le_two (b := reduce (p^h) (p^l) b) hodd hl (ha.map (reduce (p^h) (p^l)))
  have nr : ((unitRoots (p^l) (reduce (p^h) (p^l) a) (reduce (p^h) (p^l) b)).card : ℝ) ≤ 2 :=
    by exact_mod_cast n
  push_cast at bound
  exact bound.trans (mul_le_mul_of_nonneg_right nr (by positivity))

end OMA.KloostermanPower

end

/- Source module PrimePowerThreeQuarters. -/
section

namespace OMA.KloostermanPower

open Finset

theorem kloosterman_swap {R : Type*} [CommRing R] [Fintype Rˣ] (ψ : AddChar R ℂ) (a b : R) :
    kloosterman ψ a b = kloosterman ψ b a := by
  calc
    _ = ∑ u : Rˣ, ψ (phase b a u⁻¹) := by
      unfold kloosterman
      apply sum_congr rfl
      intro u _
      simp [phase, add_comm]
    _ = _ := Equiv.sum_comp (Equiv.inv Rˣ) (fun u => ψ (phase b a u))

/-- An odd prime-power Kloosterman sum with at least one unit frequency has
absolute value at most twice the size of its upper half modulus. -/
theorem odd_prime_power_stationary_bound (p r : ℕ) [Fact p.Prime] (hodd : 2 < p) (hr : 2 ≤ r)
    (a b : ZMod (p^r)) (hu : IsUnit a ∨ IsUnit b) :
    ‖kloosterman ZMod.stdAddChar a b‖ ≤ 2*(p : ℝ)^(r-r/2) := by
  let h := r-r/2
  let l := r/2
  have hl : 0 < l := by dsimp [l]; omega
  have hle : l ≤ h := by dsimp [h,l]; omega
  have general (N : ℕ) [NeZero N] (hm : N=p^h*p^l) (x y : ZMod N) (hu : IsUnit x ∨ IsUnit y) :
      ‖kloosterman ZMod.stdAddChar x y‖ ≤ 2*(p : ℝ)^h := by
    subst N
    rcases hu with hx | hy
    · exact odd_power_bound p h l hodd hl hle x y hx
    · rw [kloosterman_swap]
      exact odd_power_bound p h l hodd hl hle y x hy
  apply general (p^r) _ a b hu
  rw [← pow_add]
  congr 1
  dsimp [h,l]
  omega

/-- Three-quarter-power cancellation, uniform over odd primes and all
prime powers beyond the first, with either coefficient a unit. -/
theorem odd_prime_power_three_quarters (p r : ℕ) [Fact p.Prime] (hodd : 2 < p) (hr : 2 ≤ r)
    (a b : ZMod (p^r)) (hu : IsUnit a ∨ IsUnit b) :
    ‖kloosterman ZMod.stdAddChar a b‖ ≤ 2*(((p^r : ℕ) : ℝ)^(3/4 : ℝ)) := by
  have ex : 4*(r-r/2) ≤ 3*r := by omega
  have eR : (4 : ℝ)*((r-r/2 : ℕ) : ℝ) ≤ 3*(r : ℝ) := by exact_mod_cast ex
  have po : (1 : ℝ) ≤ p := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hodd.le)
  apply (odd_prime_power_stationary_bound p r hodd hr a b hu).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) r, ← Real.rpow_mul (Nat.cast_nonneg _),
    ← Real.rpow_natCast (p : ℝ) (r-r/2)]
  exact Real.rpow_le_rpow_of_exponent_le po (by linarith)

end OMA.KloostermanPower

end

/- Source module PrimeFactorLoss. -/
section

namespace OMA.KloostermanPower

open Finset Filter

/-- A fixed multiplicative loss per distinct prime factor is bounded by any
positive power of the modulus, uniformly over all positive integer moduli. -/
theorem prime_factor_loss (A ε : ℝ) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ q : ℕ, 0 < q → A^q.primeFactors.card ≤ C*(q : ℝ)^ε := by
  have growth : Tendsto (fun n : ℕ => (n : ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨T,hT⟩ := eventually_atTop.mp (growth.eventually_ge_atTop A)
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  refine ⟨A^T,pow_pos hA0 _,fun q hq => ?_⟩
  let S := q.primeFactors
  have small : S.filter (fun p => p < T) ⊆ range T :=
    fun p hp => mem_range.mpr (mem_filter.mp hp).2
  have sc : (S.filter (fun p => p < T)).card ≤ T := by simpa using card_le_card small
  have rad : (∏ p ∈ S, (p : ℝ)) ≤ (q : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have local_bound (p : ℕ) (hp : p ∈ S) :
      A ≤ (if p<T then A else 1)*(p : ℝ)^ε := by
    by_cases h : p<T
    · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
      simpa [h] using (le_mul_of_one_le_right hA0.le (Real.one_le_rpow hp1 hε.le))
    · simpa [h] using hT p (by omega)
  calc
    _ = ∏ _p ∈ S, A := by simp [S]
    _ ≤ ∏ p ∈ S, (if p<T then A else 1)*(p : ℝ)^ε :=
      prod_le_prod (fun _ _ => hA0.le) local_bound
    _ = A^(S.filter (fun p => p<T)).card*(∏ p ∈ S,(p : ℝ))^ε := by
      rw [prod_mul_distrib,←prod_filter,prod_const,Real.finsetProd_rpow S _ (fun _ _ => Nat.cast_nonneg _) ε]
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hA sc) (Real.rpow_le_rpow (by positivity) rad hε.le)
      (by positivity) (pow_nonneg hA0.le _)

theorem two_pow_card_primeFactors_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ q : ℕ, 0 < q → (2 : ℝ)^q.primeFactors.card ≤ C*(q : ℝ)^ε :=
  prime_factor_loss 2 ε (by norm_num) hε

end OMA.KloostermanPower

end

/- Source module GlobalKloosterman. -/
section

open Finset

namespace OMA.DaviesKloosterman

noncomputable def localProduct (q : ℕ) : ℝ :=
  (2:ℝ)^q.primeFactors.card * ((ordProj[2] q : ℕ):ℝ)^(1/4:ℝ) * (q:ℝ)^(3/4:ℝ)

private theorem product_coprime {a b : ℕ} (ha : a≠0) (hb : b≠0) (h : a.Coprime b) :
    localProduct (a*b) = localProduct a * localProduct b := by
  unfold localProduct
  rw [Nat.primeFactors_mul ha hb, Finset.card_union_of_disjoint h.disjoint_primeFactors,
    Nat.ordProj_mul 2 ha hb, pow_add]
  push_cast
  rw [Real.mul_rpow (by positivity : (0:ℝ) ≤ ordProj[2] a) (by positivity),
    Real.mul_rpow (by positivity : (0:ℝ) ≤ a) (by positivity)]
  ring

theorem bound_trivial (q : ℕ) : ModulusBound q q := by
  intro _ a b _
  calc
    _ ≤ ∑ u : (ZMod q)ˣ, ‖ZMod.stdAddChar (a*(u:ZMod q) + b*((u⁻¹ : (ZMod q)ˣ):ZMod q))‖ :=
      norm_sum_le _ _
    _ = Fintype.card (ZMod q)ˣ := by simp [ZMod.stdAddChar_apply, Circle.norm_coe]
    _ ≤ _ := by
      have h := Fintype.card_le_of_injective _ (Units.val_injective (α := ZMod q))
      rw [ZMod.card] at h
      exact_mod_cast h

private theorem coarse_prime_bound {p : ℕ} (hp : p.Prime) :
    ModulusBound p (2 * (p:ℝ)^(3/4:ℝ)) := by
  intro _ a b ha
  apply (bound_prime hp a b ha).trans
  gcongr
  calc
    (3:ℝ)^(1/4:ℝ) ≤ (16:ℝ)^(1/4:ℝ) := by gcongr; norm_num
    _ = 2 := by
      rw [show (16:ℝ) = 2^(4:ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      norm_num

private theorem product_prime_power {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    ModulusBound (p^k) (localProduct (p^k)) := by
  by_cases htwo : p=2
  · subst p
    have eq : localProduct (2^k) = 2 * (((2^k:ℕ):ℝ)) := by
      unfold localProduct
      rw [Nat.primeFactors_prime_pow hk.ne' Nat.prime_two, Finset.card_singleton, pow_one,
        Nat.ordProj_self_pow Nat.prime_two, mul_assoc, ← Real.rpow_add (by positivity)]
      norm_num
    rw [eq]
    intro a b ha
    exact (bound_trivial _ _ _ ha).trans (by linarith [Nat.cast_nonneg (2^k) (α := ℝ)])
  · have hodd : 2 < p := by have hh := hp.two_le; omega
    have two_le : 2*((p^k:ℕ):ℝ)^(3/4:ℝ) ≤ localProduct (p^k) := by
      unfold localProduct
      rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.card_singleton, pow_one]
      have hpos : 1 ≤ ((ordProj[2] (p^k) : ℕ):ℝ) := by exact_mod_cast Nat.ordProj_pos (p^k) 2
      have hh := Real.one_le_rpow hpos (by norm_num : (0:ℝ) ≤ 1/4)
      gcongr
      linarith
    by_cases one : k=1
    · have hbp : ModulusBound (p^k) (2 * ((p^k:ℕ):ℝ)^(3/4:ℝ)) := by
        rw [one, pow_one]
        intro _ x y hy
        exact coarse_prime_bound hp x y hy
      intro a b ha
      exact (hbp a b ha).trans two_le
    · let : Fact p.Prime := ⟨hp⟩
      intro a b ha
      exact (OMA.KloostermanPower.odd_prime_power_three_quarters p k hodd (by omega) a b (Or.inl ha)).trans two_le

/-- An explicit three-quarter-power bound at every modulus with unit first coefficient,
with a factor for the power of two and a factor two for each distinct prime divisor. -/
theorem all_moduli_bound (q : ℕ) : ModulusBound q (localProduct q) := by
  have hcop (a b : ℕ) (ha : 1 < a) (hb : 1 < b) (h : a.Coprime b) :
      localProduct a * localProduct b ≤ localProduct (a*b) :=
    (product_coprime (by omega) (by omega) h).ge
  intro inst a b ha
  exact bound_from_prime_powers localProduct (by simp [localProduct]) hcop
    (fun _ _ hp hk => product_prime_power hp hk) q a b ha

/-- At all moduli, the elementary Kloosterman bound is uniform up to a prescribed
power loss and a quarter power of the two-part of the modulus. -/
theorem analytic_modulus_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ q : ℕ, 0 < q → ModulusBound q
      (C * ((ordProj[2] q:ℕ):ℝ)^(1/4:ℝ) * (q:ℝ)^(3/4+ε:ℝ)) := by
  obtain ⟨C,hC,loss⟩ := OMA.KloostermanPower.two_pow_card_primeFactors_le_rpow ε hε
  refine ⟨C,hC,?_⟩
  intro q hq inst a b ha
  apply (all_moduli_bound q a b ha).trans
  unfold localProduct
  have pos : (0:ℝ) < q := by exact_mod_cast hq
  rw [Real.rpow_add pos]
  calc
    _ ≤ (C*(q:ℝ)^ε)*((ordProj[2] q:ℕ):ℝ)^(1/4:ℝ)*(q:ℝ)^(3/4:ℝ) := by
      gcongr
      exact loss q hq
    _ = _ := by ring

end OMA.DaviesKloosterman

end

/- Source module OddMultiplierBound. -/
section

namespace OMA.DaviesGauss

open OMA.DaviesKloosterman

variable {q : ℕ} [NeZero q]

end OMA.DaviesGauss

end

/- Source module MultiplierCRT. -/
section

namespace OMA.DaviesGauss

open Finset

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- The complete quadratic phase in one spatial coordinate splits at coprime moduli. -/
theorem modComplete_crt (h : m.Coprime n) (r t : ℤ)
    (bez : (m:ℤ)*r+(n:ℤ)*t=1) (s b : ZMod (m*n)) :
    let e := ZMod.chineseRemainder h
    modComplete (m*n) s b =
      modComplete m ((t:ZMod m)*(e s).1) ((t:ZMod m)*(e b).1) *
      modComplete n ((r:ZMod n)*(e s).2) ((r:ZMod n)*(e b).2) := by
  classical
  let e := ZMod.chineseRemainder h
  let f (x : ZMod m) := ZMod.stdAddChar ((t:ZMod m)*(e s).1*x^2 + (t:ZMod m)*(e b).1*x)
  let g (y : ZMod n) := ZMod.stdAddChar ((r:ZMod n)*(e s).2*y^2 + (r:ZMod n)*(e b).2*y)
  change _ = (∑ x, f x) * (∑ y, g y)
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type (fun z : ZMod m × ZMod n => f z.1*g z.2)]
  apply Fintype.sum_equiv e.toEquiv
  intro x
  rw [OMA.DaviesKloosterman.split_character h r t bez]
  change _ = f (e x).1 * g (e x).2
  simp only [f, g, e, pow_two, map_add, map_mul, Prod.fst_add, Prod.snd_add, Prod.fst_mul,
    Prod.snd_mul, mul_add, mul_assoc]

end OMA.DaviesGauss

end

/- Source module ModGaussCRT. -/
section

namespace OMA.DaviesGauss

open Finset

/-- Bézout scalings give the two quadratic phases under the Chinese remainder equivalence. -/
theorem modGauss_crt {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (r t : ℤ) (bez : (m:ℤ)*r+(n:ℤ)*t=1) (s : ZMod (m*n)) :
    let e := ZMod.chineseRemainder h
    modGauss (m*n) s = modGauss m ((t:ZMod m)*(e s).1) * modGauss n ((r:ZMod n)*(e s).2) := by
  classical
  let e := ZMod.chineseRemainder h
  let f (x : ZMod m) := ZMod.stdAddChar ((t:ZMod m)*(e s).1*x^2)
  let g (y : ZMod n) := ZMod.stdAddChar ((r:ZMod n)*(e s).2*y^2)
  change _ = (∑ x, f x) * (∑ y, g y)
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type (fun z : ZMod m × ZMod n => f z.1*g z.2)]
  apply Fintype.sum_equiv e.toEquiv
  intro x
  rw [OMA.DaviesKloosterman.split_character h r t bez]
  change _ = f (e x).1 * g (e x).2
  simp only [f, g, e, pow_two, map_mul, Prod.fst_mul, Prod.snd_mul, mul_assoc]

/-- A coefficient-uniform fourth-power identity at one modulus. -/
def FourthPowerAt (q : ℕ) : Prop := ∀ [NeZero q], ∀ s : ZMod q, IsUnit s →
    modGauss q s ^ 4 = (q:ℂ)^2

theorem fourthPowerAt_one : FourthPowerAt 1 := by
  intro _ s _
  simp [modGauss, Subsingleton.elim s 0]

theorem fourthPowerAt_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (cop : m.Coprime n) (gm : FourthPowerAt m) (gn : FourthPowerAt n) :
    FourthPowerAt (m*n) := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero n := ⟨hn.ne'⟩
  intro _ s hs
  let r := m.gcdA n
  let t := m.gcdB n
  have bez : (m:ℤ)*r+(n:ℤ)*t=1 := by
    rw [← Nat.gcd_eq_gcd_ab, cop.gcd_eq_one]
    rfl
  have ht : IsUnit (t:ZMod m) := by
    have eq := congrArg (Int.castRingHom (ZMod m)) bez
    have inv : (n:ZMod m)*(t:ZMod m)=1 := by simpa using eq
    exact (IsUnit.mul_iff.mp (inv ▸ isUnit_one)).2
  have hr : IsUnit (r:ZMod n) := by
    have eq := congrArg (Int.castRingHom (ZMod n)) bez
    have inv : (m:ZMod n)*(r:ZMod n)=1 := by simpa using eq
    exact (IsUnit.mul_iff.mp (inv ▸ isUnit_one)).2
  let e := ZMod.chineseRemainder cop
  have im : IsUnit (e s) := hs.map e.toMonoidHom
  have left : IsUnit (e s).1 := im.map (MonoidHom.fst _ _)
  have right : IsUnit (e s).2 := im.map (MonoidHom.snd _ _)
  rw [modGauss_crt cop r t bez, mul_pow, gm _ (ht.mul left), gn _ (hr.mul right)]
  simp [mul_pow]

theorem fourthPowerAt_of_odd_prime_powers
    (primePowers : ∀ p k : ℕ, p.Prime → p ≠ 2 → 0 < k → FourthPowerAt (p^k)) :
    ∀ q : ℕ, Odd q → FourthPowerAt q := by
  apply Nat.recOnPosPrimePosCoprime (motive := fun q => Odd q → FourthPowerAt q)
  · intro p k hp hk ho
    have hn : p ≠ 2 := by
      intro heq
      subst p
      exact ho.not_two_dvd_nat (dvd_pow_self 2 hk.ne')
    intro inst s hs
    exact primePowers p k hp hn hk s hs
  · intro h
    simp at h
  · intro _
    exact fourthPowerAt_one
  · intro a b ha hb cop ia ib hodd
    obtain ⟨hao,hbo⟩ := Nat.odd_mul.mp hodd
    exact fourthPowerAt_coprime (by omega) (by omega) cop (ia hao) (ib hbo)

end OMA.DaviesGauss

end

/- Source module GaussDigits. -/
section

namespace OMA.DaviesGauss

open Finset

noncomputable def natChar (q : ℕ) [NeZero q] (n : ℕ) : ℂ :=
  ZMod.stdAddChar (n : ZMod q)

private def residueEquiv (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := (i.val : ZMod n)
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv i := Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt])
  right_inv := ZMod.natCast_zmod_val

theorem gauss_nat_sum (q c : ℕ) [NeZero q] :
    modGauss q (c : ZMod q) = ∑ i : Fin q, natChar q (c*i.val^2) := by
  unfold modGauss
  rw [← Equiv.sum_comp (residueEquiv q)]
  apply sum_congr rfl
  intro i _
  simp [natChar, residueEquiv]

theorem sum_fin_digits (m n : ℕ) (f : ℕ → ℂ) :
    ∑ x : Fin (m*n), f x.val = ∑ i : Fin m, ∑ j : Fin n, f (j.val+n*i.val) := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  rfl

theorem natChar_dilate {q n : ℕ} [NeZero q] [NeZero n] (m x : ℕ) (hn : n=q*m) :
    natChar n (m*x) = natChar q x := by
  have hn' : (n:ℂ) = (q:ℂ)*(m:ℂ) := by exact_mod_cast hn
  have hm : (m:ℂ) ≠ 0 := by
    have hh : m ≠ 0 := by rintro rfl; simp [NeZero.ne n] at hn
    exact_mod_cast hh
  unfold natChar
  rw [← Int.cast_natCast (R:=ZMod n) (m*x), ← Int.cast_natCast (R:=ZMod q) x]
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  rw [hn']
  field_simp

theorem natChar_linear (q d : ℕ) [NeZero q] : ∑ i : Fin q, natChar q (d*i.val) =
    if (d:ZMod q) = 0 then (q:ℂ) else 0 := by
  have eq : ∑ i : Fin q, natChar q (d*i.val) =
      ∑ x : ZMod q, ZMod.stdAddChar ((d:ZMod q)*x) := by
    rw [← Equiv.sum_comp (residueEquiv q)]
    apply sum_congr rfl
    intro i _
    simp [natChar, residueEquiv]
  rw [eq]
  split_ifs with h
  · simp [h]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)

/-- Split off the high base-p digit t; the quadratic and the middle-digit terms vanish mod p²r. -/
theorem high_digit (p r : ℕ) [NeZero p] [NeZero r] (c a b t : ℕ) :
    natChar (p*(r*p)) (c*(a+p*b+(r*p)*t)^2) =
      natChar (p*(r*p)) (c*(a+p*b)^2) * natChar p (2*c*a*t) := by
  rw [← natChar_dilate (n:=p*(r*p)) (r*p) (2*c*a*t) rfl]
  unfold natChar
  rw [← AddChar.map_add_eq_mul]
  congr 1
  push_cast
  have hz : (p:ZMod (p*(r*p)))*((r:ZMod (p*(r*p)))*p)=0 := by
    simpa only [Nat.cast_mul] using ZMod.natCast_self (p*(r*p))
  linear_combination (2*c*b*t+c*r*t^2)*hz

end OMA.DaviesGauss

end

/- Source module GaussRecurrence. -/
section

namespace OMA.DaviesGauss

open Finset

theorem gauss_recurrence (p r c : ℕ) [Fact p.Prime] [NeZero r] (ho : 2<p)
    (hc : (c:ZMod p) ≠ 0) : modGauss (p*(r*p)) (c:ZMod (p*(r*p))) =
      (p:ℂ)*modGauss r (c:ZMod r) := by
  have h2 : (2:ZMod p) ≠ 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) ho)
  have freq (a : Fin p) : (↑(2*c*a.val) : ZMod p) = 0 ↔ a=0 := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, mul_eq_zero, hc, h2, false_or]
    rw [ZMod.natCast_eq_zero_iff]
    constructor
    · intro hd
      apply Fin.ext
      exact Nat.eq_zero_of_dvd_of_lt hd a.isLt
    · rintro rfl
      simp
  have dil (b : Fin r) : natChar (p*(r*p)) (c*(p*b.val)^2) = natChar r (c*b.val^2) := by
    rw [show c*(p*b.val)^2=(p*p)*(c*b.val^2) by ring]
    exact natChar_dilate (p*p) _ (by ring)
  rw [gauss_nat_sum, gauss_nat_sum, sum_fin_digits p (r*p) (fun x => natChar (p*(r*p)) (c*x^2))]
  have split (t : Fin p) := sum_fin_digits r p
    (fun x => natChar (p*(r*p)) (c*(x+(r*p)*t.val)^2))
  simp_rw [split]
  change (∑ t : Fin p, ∑ b : Fin r, ∑ a : Fin p,
    natChar (p*(r*p)) (c*(a.val+p*b.val+(r*p)*t.val)^2)) = _
  rw [Finset.sum_comm, Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  simp_rw [high_digit, ← mul_sum, natChar_linear]
  simp only [freq]
  simp [dil]
  ring

end OMA.DaviesGauss

end

/- Source module QuadraticComplete. -/
section

namespace OMA.DaviesGauss

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def completeSum (ψ : AddChar F ℂ) (s b : F) : ℂ :=
  ∑ x : F, ψ (s*x^2 + b*x)

noncomputable def complexQuadratic (F : Type*) [Field F] [Fintype F] [DecidableEq F] : MulChar F ℂ :=
  (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

theorem square_sum_eq_gauss (hF : ringChar F ≠ 2) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) :
    ∑ x : F, ψ (x^2) = gaussSum (complexQuadratic F) ψ := by
  have count (a : F) : ((univ.filter (fun x : F => x^2=a)).card : ℂ) =
      (quadraticChar F a : ℂ) + 1 := by
    have hz := quadraticChar_card_sqrts hF a
    have sets : ({x : F | x^2 = a} : Set F).toFinset = univ.filter (fun x : F => x^2=a) := by
      ext x
      simp
    rw [sets] at hz
    exact_mod_cast hz
  calc
    _ = ∑ a : F, ∑ _x ∈ univ.filter (fun x : F => x^2=a), ψ a :=
      (Finset.sum_fiberwise' univ (fun x : F => x^2) ψ).symm
    _ = ∑ a : F, ((quadraticChar F a : ℂ) + 1) * ψ a := by
      simp only [sum_const, nsmul_eq_mul, count]
    _ = _ := by simp [add_mul, sum_add_distrib, AddChar.sum_eq_zero_of_ne_one hψ,
      gaussSum, complexQuadratic]

/-- The fourth power of the repeated one-dimensional factor in four dimensions. -/
theorem completeSum_zero_fourth (hF : ringChar F ≠ 2) (ψ : AddChar F ℂ)
    (hp : ψ.IsPrimitive) (s : F) (hs : s ≠ 0) :
    (completeSum ψ s 0)^4 = (Fintype.card F : ℂ)^2 := by
  have he : ψ.mulShift s ≠ 1 := hp hs
  have hq := gaussSum_sq
    ((MulChar.ringHomComp_ne_one_iff (show Function.Injective (Int.castRingHom ℂ) from
      Int.cast_injective)).mpr (quadraticChar_ne_one hF))
    ((quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ)) (AddChar.IsPrimitive.of_ne_one he)
  have hgs : completeSum ψ s 0 = gaussSum (complexQuadratic F) (ψ.mulShift s) := by
    simpa [completeSum, AddChar.mulShift_apply] using square_sum_eq_gauss hF (ψ.mulShift s) he
  change gaussSum (complexQuadratic F) (ψ.mulShift s) ^ 2 =
    complexQuadratic F (-1) * Fintype.card F at hq
  have hsign : (complexQuadratic F (-1))^2 = 1 := by
    change ((quadraticChar F (-1) : ℤ) : ℂ)^2 = 1
    exact_mod_cast quadraticChar_sq_one (F := F) (neg_ne_zero.mpr one_ne_zero)
  rw [hgs, show 4=2*2 by rfl, pow_mul, hq, mul_pow, hsign, one_mul]

end OMA.DaviesGauss

end

/- Source module PrimePowerGauss. -/
section

namespace OMA.DaviesGauss

theorem fourthPowerAt_prime (p : ℕ) [Fact p.Prime] (ho : 2 < p) : FourthPowerAt p := by
  intro _ s hs
  have h := completeSum_zero_fourth ((ZMod.ringChar_zmod_n p).trans_ne (by omega)) _
    (ZMod.isPrimitive_stdAddChar p) s hs.ne_zero
  simpa only [completeSum, modGauss, zero_mul, add_zero, ZMod.card] using h

theorem fourthPowerAt_primePower (p k : ℕ) [Fact p.Prime] (ho : 2<p) : FourthPowerAt (p^k) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [pow_zero]
    intro _ s hs
    exact fourthPowerAt_one s hs
  | one =>
    rw [pow_one]
    intro _ s hs
    exact fourthPowerAt_prime p ho s hs
  | more k ih _ =>
    rw [show p^(k+2) = p*(p^k*p) by ring]
    intro _ s hs
    obtain ⟨c,rfl⟩ := ZMod.natCast_zmod_surjective s
    have hp : p ∣ p*(p^k*p) := dvd_mul_right p _
    have hk : p^k ∣ p*(p^k*p) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hpunit := hs.map (ZMod.castHom hp (ZMod p))
    have hkunit := hs.map (ZMod.castHom hk (ZMod (p^k)))
    rw [map_natCast] at hpunit hkunit
    rw [gauss_recurrence p (p^k) c ho hpunit.ne_zero, mul_pow, ih _ hkunit]
    push_cast
    ring

theorem fourthPowerAt_odd {q : ℕ} (h : Odd q) : FourthPowerAt q :=
  fourthPowerAt_of_odd_prime_powers (fun p k hp hp2 _ => by
    let : Fact p.Prime := ⟨hp⟩
    intro _ s hs
    exact fourthPowerAt_primePower p k (by have := hp.two_le; omega) s hs) q h

end OMA.DaviesGauss

end

/- Source module EvenGauss. -/
section

open Finset ComplexConjugate

namespace OMA.DaviesGauss

variable {q : ℕ} [NeZero q]

private theorem orthog (k : ZMod q) : ∑ y : ZMod q, ZMod.stdAddChar (k*y) =
    if k=0 then (q:ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)

private theorem conj_char (t : ZMod q) : conj (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  change conj (ZMod.toCircle t : ℂ) = ((ZMod.toCircle (-t) : Circle) : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

private theorem doubling_kernel_card : (#(univ.filter fun x : ZMod q => 2*x=0)) ≤ 2 := by
  classical
  have subset : (univ.filter fun x : ZMod q => 2*x=0) ⊆ {0, ((q/2 : ℕ):ZMod q)} := by
    intro x hx
    have eq : -x = x := neg_eq_iff_add_eq_zero.mpr (by simpa [two_mul] using (mem_filter.mp hx).2)
    rcases (ZMod.neg_eq_self_iff x).mp eq with hz | hh
    · simp [hz]
    · have val : q/2 = x.val := by omega
      simp [val]
  exact (card_le_card subset).trans (by simpa using card_insert_le (0 : ZMod q) {((q/2:ℕ):ZMod q)})

/-- Differencing the quadratic phase leaves only the kernel of doubling. This gives
a bound that remains valid at even moduli, including every power of two. -/
theorem modComplete_sq_le (s : (ZMod q)ˣ) (b : ZMod q) : ‖modComplete q s b‖^2 ≤ 2*q := by
  classical
  let ψ := (ZMod.stdAddChar (N := q))
  let g (x : ZMod q) := ψ ((s : ZMod q)*x^2+b*x)
  have pair (y h : ZMod q) : g (h+y)*conj (g y) = g h * ψ ((2*(s:ZMod q)*h)*y) := by
    unfold g ψ
    rw [conj_char, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have eq : (‖modComplete q s b‖:ℂ)^2 = ∑ h : ZMod q,
      if 2*h=0 then g h * (q:ℂ) else 0 := by
    rw [← Complex.mul_conj']
    change (∑ x,g x)*conj (∑ y,g y) = _
    rw [map_sum, Finset.mul_sum]
    simp only [Finset.sum_mul]
    calc
      _ = ∑ y : ZMod q, ∑ h : ZMod q, g (h+y)*conj (g y) := by
        apply Finset.sum_congr rfl
        intro y _
        exact (Equiv.sum_comp (Equiv.addRight y) (fun h => g h * conj (g y))).symm
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [pair, ← Finset.mul_sum, ψ, orthog]
        apply Finset.sum_congr rfl
        intro h _
        have hk : 2*(s:ZMod q)*h=0 ↔ 2*h=0 := by
          rw [show 2*(s:ZMod q)*h=(s:ZMod q)*(2*h) by ring]
          exact s.isUnit.mul_right_eq_zero
        simp [hk]
  have hn := congrArg norm eq
  simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm] at hn
  rw [hn, ← Finset.sum_filter]
  calc
    _ ≤ ∑ h ∈ univ.filter (fun x : ZMod q => 2*x=0), ‖g h*(q:ℂ)‖ := norm_sum_le _ _
    _ = ((univ.filter fun x : ZMod q => 2*x=0).card:ℝ)*q := by
      simp [g,ψ,ZMod.stdAddChar_apply,Circle.norm_coe]
    _ ≤ _ := by gcongr; exact_mod_cast (doubling_kernel_card (q := q))

end OMA.DaviesGauss

end

/- Source module ModulusTail. -/
section

namespace OMA.DaviesMagyar

open Filter
open scoped Topology

/-- Power weight corrected by the valuation at two. -/
noncomputable def dyadicWeight (s b : ℝ) (q : ℕ) : ℝ :=
  (q : ℝ)^(-s) * (2 : ℝ)^((q.factorization 2 : ℝ)*b)

private def dyadicParts (q : ℕ) : ℕ × ℕ := (q.factorization 2, ordCompl[2] q)

private theorem parts_inverse (q : ℕ) : 2^(dyadicParts q).1 * (dyadicParts q).2 = q :=
  Nat.ordProj_mul_ordCompl_eq_self q 2

private theorem parts_injective : Function.Injective dyadicParts :=
  (show Function.LeftInverse (fun p : ℕ × ℕ => 2^p.1*p.2) dyadicParts from parts_inverse).injective

private theorem factor_weight (s b : ℝ) (q : ℕ) :
    dyadicWeight s b q = ((2 : ℝ)^(b-s))^(dyadicParts q).1 * ((dyadicParts q).2 : ℝ)^(-s) := by
  let j := (dyadicParts q).1
  let m := (dyadicParts q).2
  have factor : (q : ℝ) = (2 : ℝ)^j*(m : ℝ) := by exact_mod_cast (parts_inverse q).symm
  change (q : ℝ)^(-s)*(2 : ℝ)^((j : ℝ)*b) = ((2 : ℝ)^(b-s))^j*(m : ℝ)^(-s)
  rw [factor, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast 2 j,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul_natCast (by norm_num)]
  calc
    _ = ((2 : ℝ)^((j : ℝ)*(-s))*(2 : ℝ)^((j : ℝ)*b))*(m : ℝ)^(-s) := by ring
    _ = _ := by rw [← Real.rpow_add (by norm_num)]; ring_nf

/-- The odd cofactor belongs to an ordinary p-series, and the 2-adic exponent
belongs to a geometric series of ratio `2^(b-s)`. -/
theorem summable_dyadicWeight (s b : ℝ) (hs : 1 < s) (hb : b < s) :
    Summable (dyadicWeight s b) := by
  have geo : Summable (fun j : ℕ => ((2 : ℝ)^(b-s))^j) :=
    summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have pseries : Summable (fun m : ℕ => (m : ℝ)^(-s)) := Real.summable_nat_rpow.mpr (by linarith)
  have prod := geo.mul_of_nonneg pseries (fun j => by positivity) (fun m => by positivity)
  exact (prod.comp_injective parts_injective).congr (fun q => (factor_weight s b q).symm)

end OMA.DaviesMagyar

end

/- Source module CompositeMultiplier. -/
section

namespace OMA.DaviesGauss

open OMA.DaviesMagyar

theorem summable_multiplier_majorant (ε : ℝ) (hε : ε < 1/4) :
    Summable (fun q : ℕ => ((ordProj[2] q:ℕ):ℝ)^(1/4:ℝ)*(q:ℝ)^(-5/4+ε)) := by
  apply (summable_dyadicWeight (5/4-ε) (1/4) (by linarith) (by linarith)).congr
  intro q
  unfold dyadicWeight
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2:ℝ) (q.factorization 2),
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [show -(5/4-ε) = (-5/4+ε:ℝ) by ring, mul_comm]

end OMA.DaviesGauss

end

/- Source module FareyWeights. -/
section

namespace OMA.DaviesGauss

noncomputable def logWeight (q : ℕ) : ℝ :=
  (1+Real.log q) * (((ordProj[2] q:ℕ):ℝ)^(1/4:ℝ) * (q:ℝ)^(-5/4+1/16:ℝ))

theorem log_factor_le {q : ℕ} (hq : 0 < q) :
    1+Real.log q ≤ 17 * (q:ℝ)^(1/16:ℝ) := by
  have h1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hpow := Real.one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 1/16)
  have hlog := Real.log_natCast_le_rpow_div q (by norm_num : (0:ℝ)<1/16)
  linarith

theorem summable_logWeight : Summable logWeight := by
  have base := summable_multiplier_majorant (1/8:ℝ) (by norm_num)
  apply Summable.of_nonneg_of_le (fun q => by unfold logWeight; positivity) _ (base.mul_left 17)
  intro q
  rcases q.eq_zero_or_pos with rfl | hq
  · norm_num [logWeight, Real.zero_rpow]
  · have hq' : (0:ℝ)<q := by exact_mod_cast hq
    calc
      logWeight q ≤ (17*(q:ℝ)^(1/16:ℝ)) *
        (((ordProj[2] q:ℕ):ℝ)^(1/4:ℝ) * (q:ℝ)^(-5/4+1/16:ℝ)) :=
        mul_le_mul_of_nonneg_right (log_factor_le hq) (by positivity)
      _ = 17 * (((ordProj[2] q:ℕ):ℝ)^(1/4:ℝ) *
        ((q:ℝ)^(1/16:ℝ)*(q:ℝ)^(-5/4+1/16:ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_add hq']; norm_num

/-- A single cutoff controls all finite collections of denominators even with the logarithm
from inverse-interval completion. -/
theorem finite_logWeight_tail (C δ : ℝ) (hδ : 0 < δ) : ∃ Q : ℕ, 0 < Q ∧
    ∀ S : Finset ℕ, (∀ q ∈ S, Q ≤ q) → (∑ q ∈ S, C*logWeight q) < δ := by
  obtain ⟨T,hT⟩ := summable_iff_vanishing_norm.mp (summable_logWeight.mul_left C) δ hδ
  refine ⟨T.sup id+1, Nat.succ_pos _, ?_⟩
  intro S hS
  have dis : Disjoint S T := Finset.disjoint_left.mpr fun {q} hq ht =>
    (Nat.not_succ_le_self (T.sup id)) ((hS q hq).trans (Finset.le_sup (f:=id) ht))
  exact (le_abs_self _).trans_lt (hT S dis)

theorem prime_log_error (p : ℕ) (hp : 0 < p) :
    (1 + Real.log p) / (p:ℝ) ≤ 17*(p:ℝ)^(-15/16:ℝ) := by
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  rw [div_le_iff₀ hp']
  calc
    _ ≤ _ := log_factor_le hp
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add_one hp'.ne']
      norm_num

end OMA.DaviesGauss

end

/- Source module TwistedMultiplier. -/
section

namespace OMA.DaviesGauss

open Finset OMA.DaviesKloosterman

noncomputable def twistedMultiplier (q : ℕ) [NeZero q] (t n : ZMod q) (b : Fin 4 → ZMod q) : ℂ :=
  ∑ s : (ZMod q)ˣ, ZMod.stdAddChar (t*(↑(s⁻¹):ZMod q)) *
    (ZMod.stdAddChar (-(s:ZMod q)*n) * ∏ i : Fin 4, modComplete q s (b i))

variable {q : ℕ} [NeZero q]

@[simp] theorem twistedMultiplier_zero (n : ZMod q) (b : Fin 4 → ZMod q) :
    twistedMultiplier q 0 n b = modMultiplier q n b := by
  simp only [twistedMultiplier, modMultiplier, zero_mul, AddChar.map_zero_eq_one, one_mul]

theorem twistedMultiplier_eq_unitSum (h : Odd q)
    (fourth : ∀ s : (ZMod q)ˣ, (modGauss q s)^4 = (q:ℂ)^2)
    (t n : ZMod q) (b : Fin 4 → ZMod q) :
    twistedMultiplier q t n b = (q:ℂ)^2 * unitSum q (-n) (modDual h b + t) := by
  unfold twistedMultiplier unitSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [modComplete_product h fourth s b]
  rw [mul_left_comm (ZMod.stdAddChar (-(s:ZMod q)*n)), mul_left_comm _ ((q:ℂ)^2)]
  simp only [← AddChar.map_add_eq_mul]
  congr 2
  ring

theorem norm_twistedMultiplier_le (h : Odd q)
    (fourth : ∀ s : (ZMod q)ˣ, (modGauss q s)^4 = (q:ℂ)^2)
    {T : ℝ} (bound : ModulusBound q T)
    (t n : ZMod q) (hn : IsUnit n) (b : Fin 4 → ZMod q) :
    ‖twistedMultiplier q t n b‖ ≤ (q:ℝ)^2*T := by
  rw [twistedMultiplier_eq_unitSum h fourth, norm_mul, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (bound _ _ hn.neg) (sq_nonneg _)

end OMA.DaviesGauss

end

/- Source module RadiusPrime. -/
section

namespace OMA.DaviesGauss

open Finset OMA.DaviesKloosterman

theorem radius_unit_below {p q : ℕ} (hp : p.Prime) (hq : 0 < q) (hqp : q < p) :
    IsUnit ((p:ZMod q)^2) :=
  ((ZMod.isUnit_iff_coprime p q).mpr (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hq hqp))).pow 2

theorem unitSum_zero_prime {p : ℕ} [Fact p.Prime] (d : ZMod p) :
    unitSum p 0 d = (if d=0 then (p:ℂ) else 0) - 1 := by
  let f := fun x : ZMod p => ZMod.stdAddChar (d*x)
  let e : (ZMod p)ˣ ↪ ZMod p := ⟨Units.val, Units.val_injective⟩
  have er : univ.map e = univ \ {(0:ZMod p)} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, e] using! (isUnit_iff_ne_zero : IsUnit x ↔ x ≠ 0)
  have tot : ∑ x : ZMod p, f x = if d=0 then (p:ℂ) else 0 := by
    split_ifs with h
    · simp [f,h]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)
  calc
    _ = ∑ u : (ZMod p)ˣ, f ((u⁻¹ : (ZMod p)ˣ) : ZMod p) := by simp only [unitSum, f, zero_mul, zero_add]
    _ = ∑ u : (ZMod p)ˣ, f (u:ZMod p) := Equiv.sum_comp (Equiv.inv (ZMod p)ˣ) (fun u => f (u:ZMod p))
    _ = ∑ x ∈ univ \ {(0:ZMod p)}, f x := by rw [← er, Finset.sum_map]; rfl
    _ = _ := by
      have eq := Finset.sum_sdiff ({(0:ZMod p)} : Finset (ZMod p)).subset_univ (f:=f)
      rw [sum_singleton, tot] at eq
      simpa only [f, mul_zero, AddChar.map_zero_eq_one] using eq_sub_of_add_eq eq

/-- At the single Farey level q=p the twisted multiplier is evaluated exactly, including
the dual isotropic cone. -/
theorem twistedMultiplier_prime_radius_exact (p : ℕ) [Fact p.Prime] (hodd : Odd p)
    (t : ZMod p) (b : Fin 4 → ZMod p) :
    twistedMultiplier p t ((p:ZMod p)^2) b =
      (p:ℂ)^2 * ((if modDual hodd b + t=0 then (p:ℂ) else 0)-1) := by
  rw [twistedMultiplier_eq_unitSum hodd (fun s => fourthPowerAt_odd hodd _ s.isUnit)]
  simp only [ZMod.natCast_self, zero_pow (by decide : 2 ≠ 0), neg_zero, unitSum_zero_prime]

theorem twistedMultiplier_prime_radius_bound (p : ℕ) [Fact p.Prime] (hodd : Odd p)
    (t : ZMod p) (b : Fin 4 → ZMod p) :
    ‖twistedMultiplier p t ((p:ZMod p)^2) b‖ / (p:ℝ)^4 ≤ (p:ℝ)⁻¹ := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  rw [twistedMultiplier_prime_radius_exact p hodd t b, norm_mul, norm_pow, Complex.norm_natCast]
  apply (div_le_iff₀ (pow_pos hp 4)).mpr
  have heq : (p:ℝ)⁻¹*(p:ℝ)^4 = (p:ℝ)^2*p := by field_simp
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  split_ifs
  · have h : ‖(p:ℂ)-1‖ = (p:ℝ)-1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith [h]
  · simpa using hp1

end OMA.DaviesGauss

end

/- Source module TwistedOddBound. -/
section

namespace OMA.DaviesGauss

open OMA.DaviesKloosterman

/-- The odd-part coefficient estimate is uniform in the inverse-residue twist. -/
theorem normalized_twistedMultiplier_odd_eps (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ (q : ℕ) [NeZero q], Odd q →
      ∀ t n : ZMod q, IsUnit n → ∀ b : Fin 4 → ZMod q,
        ‖twistedMultiplier q t n b‖ / (q:ℝ)^4 ≤ C*(q:ℝ)^(-5/4+ε) := by
  obtain ⟨C,hC,bounds⟩ := analytic_modulus_bound ε hε
  refine ⟨C,hC,?_⟩
  intro q _ h t n hn b
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have ord : ordProj[2] q = 1 := by
    rw [Nat.factorization_eq_zero_of_not_dvd h.not_two_dvd_nat, pow_zero]
  have bound : ModulusBound q (C*(q:ℝ)^(3/4+ε:ℝ)) := by
    intro _ a b' ha
    simpa only [ord, Nat.cast_one, Real.one_rpow, mul_one] using bounds q (NeZero.pos q) a b' ha
  apply (div_le_iff₀ (pow_pos hq 4)).mpr
  calc
    _ ≤ _ := norm_twistedMultiplier_le h (fun s => fourthPowerAt_odd h _ s.isUnit) bound t n hn b
    _ = C*((q:ℝ)^2*(q:ℝ)^(3/4+ε)) := by ring
    _ = C*((q:ℝ)^(-5/4+ε)*(q:ℝ)^4) := by
      rw [← Real.rpow_natCast (q:ℝ) 2, ← Real.rpow_natCast (q:ℝ) 4,
        ← Real.rpow_add hq, ← Real.rpow_add hq]
      congr 2
      ring
    _ = _ := by ring

end OMA.DaviesGauss

end

/- Source module TwistedMultiplierCRT. -/
section

namespace OMA.DaviesGauss

open Finset

variable {m n : ℕ} [NeZero m] [NeZero n]

private theorem square_mul_scaled_inv {R : Type*} [CommRing R] (v u : Rˣ) (w : R) :
    ((v:R)^2*w)*(↑((v*u)⁻¹):R) = (v:R)*(w*(↑(u⁻¹):R)) := by
  rw [mul_inv_rev, Units.val_mul]
  calc
    _ = ((v:R)*(↑(v⁻¹):R))*((v:R)*(w*(↑(u⁻¹):R))) := by ring
    _ = _ := by rw [show (v:R)*(↑(v⁻¹):R) = 1 from v.val_inv, one_mul]

/-- The inverse-unit twist acquires a square of the local CRT scaling coefficient. -/
theorem twistedMultiplier_crt (h : m.Coprime n) (r t : ℤ)
    (bez : (m:ℤ)*r+(n:ℤ)*t=1) (w N : ZMod (m*n)) (b : Fin 4 → ZMod (m*n)) :
    let e := ZMod.chineseRemainder h
    twistedMultiplier (m*n) w N b =
      twistedMultiplier m ((t:ZMod m)^2*(e w).1) (e N).1 (fun i => (t:ZMod m)*(e (b i)).1) *
      twistedMultiplier n ((r:ZMod n)^2*(e w).2) (e N).2 (fun i => (r:ZMod n)*(e (b i)).2) := by
  classical
  let e := ZMod.chineseRemainder h
  have ht : IsUnit (t:ZMod m) := by
    have eq := congrArg (Int.castRingHom (ZMod m)) bez
    have inv : (n:ZMod m)*(t:ZMod m)=1 := by simpa using eq
    exact (IsUnit.mul_iff.mp (inv ▸ isUnit_one)).2
  have hr : IsUnit (r:ZMod n) := by
    have eq := congrArg (Int.castRingHom (ZMod n)) bez
    have inv : (m:ZMod n)*(r:ZMod n)=1 := by simpa using eq
    exact (IsUnit.mul_iff.mp (inv ▸ isUnit_one)).2
  let φ := (Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
  let φ' := φ.toEquiv.trans (Equiv.prodCongr (Equiv.mulLeft ht.unit) (Equiv.mulLeft hr.unit))
  let f (u : (ZMod m)ˣ) := ZMod.stdAddChar (((t:ZMod m)^2*(e w).1)*(↑(u⁻¹):ZMod m)) *
    (ZMod.stdAddChar (-(u:ZMod m)*(e N).1) * ∏ i : Fin 4, modComplete m u ((t:ZMod m)*(e (b i)).1))
  let g (v : (ZMod n)ˣ) := ZMod.stdAddChar (((r:ZMod n)^2*(e w).2)*(↑(v⁻¹):ZMod n)) *
    (ZMod.stdAddChar (-(v:ZMod n)*(e N).2) * ∏ i : Fin 4, modComplete n v ((r:ZMod n)*(e (b i)).2))
  change _ = (∑ u,f u)*(∑ v,g v)
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type
    (fun z : (ZMod m)ˣ × (ZMod n)ˣ => f z.1*g z.2)]
  apply Fintype.sum_equiv φ'
  intro u
  have hleft : (((φ' u).1 : (ZMod m)ˣ) : ZMod m) = (t:ZMod m)*(e (u:ZMod (m*n))).1 := by
    change (ht.unit : ZMod m)*(e (u:ZMod (m*n))).1 = _
    rw [ht.unit_spec]
  have hright : (((φ' u).2 : (ZMod n)ˣ) : ZMod n) = (r:ZMod n)*(e (u:ZMod (m*n))).2 := by
    change (hr.unit : ZMod n)*(e (u:ZMod (m*n))).2 = _
    rw [hr.unit_spec]
  have twistL : ((t:ZMod m)^2*(e w).1)*(↑(((φ' u).1)⁻¹):ZMod m) =
      (t:ZMod m)*((e w).1*(e (↑(u⁻¹):ZMod (m*n))).1) := by
    rw [show (φ' u).1 = ht.unit*(φ u).1 from rfl,
      ← (show (↑(((φ u).1)⁻¹):ZMod m) = (e (↑(u⁻¹):ZMod (m*n))).1 from rfl)]
    simpa only [ht.unit_spec] using square_mul_scaled_inv ht.unit (φ u).1 (e w).1
  have twistR : ((r:ZMod n)^2*(e w).2)*(↑(((φ' u).2)⁻¹):ZMod n) =
      (r:ZMod n)*((e w).2*(e (↑(u⁻¹):ZMod (m*n))).2) := by
    rw [show (φ' u).2 = hr.unit*(φ u).2 from rfl,
      ← (show (↑(((φ u).2)⁻¹):ZMod n) = (e (↑(u⁻¹):ZMod (m*n))).2 from rfl)]
    simpa only [hr.unit_spec] using square_mul_scaled_inv hr.unit (φ u).2 (e w).2
  change ZMod.stdAddChar (w*(↑(u⁻¹):ZMod (m*n))) *
    (ZMod.stdAddChar (-(u:ZMod (m*n))*N) * _) = f (φ' u).1 * g (φ' u).2
  rw [OMA.DaviesKloosterman.split_character h r t bez (w*(↑(u⁻¹):ZMod (m*n))),
    OMA.DaviesKloosterman.split_character h r t bez (-(u:ZMod (m*n))*N)]
  simp_rw [modComplete_crt h r t bez]
  rw [Finset.prod_mul_distrib]
  dsimp only [f,g]
  rw [twistL,twistR]
  simp only [hleft,hright,e,map_mul,map_neg,Prod.fst_mul,Prod.snd_mul,
    Prod.fst_neg,Prod.snd_neg,neg_mul,mul_neg,mul_assoc]
  ring

end OMA.DaviesGauss

end

/- Source module EvenTwist. -/
section

open Finset

namespace OMA.DaviesGauss

theorem twistedMultiplier_crude {q : ℕ} [NeZero q] (t n : ZMod q) (b : Fin 4 → ZMod q) :
    ‖twistedMultiplier q t n b‖ ≤ 4*(q:ℝ)^3 := by
  have hcard : (Fintype.card (ZMod q)ˣ:ℝ) ≤ q := by
    have h := Fintype.card_le_of_injective _ (Units.val_injective (α := ZMod q))
    rw [ZMod.card] at h
    exact_mod_cast h
  unfold twistedMultiplier
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul, norm_prod]
  calc
    _ ≤ ∑ _ : (ZMod q)ˣ, ∏ _ : Fin 4, Real.sqrt (2*(q:ℝ)) := by
      apply Finset.sum_le_sum
      intro s _
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      exact fun i _ => Real.le_sqrt_of_sq_le (modComplete_sq_le s (b i))
    _ = (Fintype.card (ZMod q)ˣ:ℝ)*(2*q)^2 := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul]
      rw [show 4=2*2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
    _ ≤ (q:ℝ)*(2*q)^2 := by gcongr
    _ = _ := by ring

end OMA.DaviesGauss

end

/- Source module CompositeTwist. -/
section

namespace OMA.DaviesGauss

/-- Estimate the product of a quadratic differencing bound and an odd-part bound. -/
private theorem normalized_product_estimate {m k : ℕ} [NeZero m] [NeZero k]
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) {X Y : ℂ}
    (left : ‖X‖ ≤ 4*(m:ℝ)^3) (right : ‖Y‖/(k:ℝ)^4 ≤ C*(k:ℝ)^(-5/4+ε)) :
    ‖X*Y‖/((m*k:ℕ):ℝ)^4 ≤ (4*C)*(m:ℝ)^(1/4:ℝ)*((m*k:ℕ):ℝ)^(-5/4+ε) := by
  have hm : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hk : (0:ℝ) < k := by exact_mod_cast NeZero.pos k
  have small : ‖X‖/(m:ℝ)^4 ≤ 4*(m:ℝ)^(-1:ℝ) := by
    apply (div_le_iff₀ (pow_pos hm 4)).mpr
    apply left.trans
    rw [Real.rpow_neg_one]
    field_simp
    rfl
  have correction : (m:ℝ)^(-1:ℝ) ≤ (m:ℝ)^(1/4:ℝ)*(m:ℝ)^(-5/4+ε) := by
    rw [← Real.rpow_add hm]
    apply Real.rpow_le_rpow_of_exponent_le hm1
    linarith
  calc
    _ = (‖X‖/(m:ℝ)^4)*(‖Y‖/(k:ℝ)^4) := by rw [norm_mul, Nat.cast_mul, mul_pow]; ring
    _ ≤ (4*(m:ℝ)^(-1:ℝ))*(C*(k:ℝ)^(-5/4+ε)) := mul_le_mul small right (by positivity) (by positivity)
    _ ≤ (4*((m:ℝ)^(1/4:ℝ)*(m:ℝ)^(-5/4+ε)))*(C*(k:ℝ)^(-5/4+ε)) := by gcongr
    _ = _ := by rw [Nat.cast_mul, Real.mul_rpow hm.le hk.le]; ring

private theorem twisted_product_bound {m k : ℕ} [NeZero m] [NeZero k]
    (cop : m.Coprime k) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (oddBound : ∀ t n : ZMod k, IsUnit n → ∀ b : Fin 4 → ZMod k,
      ‖twistedMultiplier k t n b‖ / (k:ℝ)^4 ≤ C*(k:ℝ)^(-5/4+ε))
    (w n : ZMod (m*k)) (hn : IsUnit n) (b : Fin 4 → ZMod (m*k)) :
    ‖twistedMultiplier (m*k) w n b‖ / (((m*k:ℕ):ℝ)^4) ≤
      (4*C)*(m:ℝ)^(1/4:ℝ)*((m*k:ℕ):ℝ)^(-5/4+ε) := by
  let r := m.gcdA k
  let t := m.gcdB k
  have bez : (m:ℤ)*r+(k:ℤ)*t=1 := by
    rw [← Nat.gcd_eq_gcd_ab, cop.gcd_eq_one]; rfl
  let e := ZMod.chineseRemainder cop
  have hnk : IsUnit (e n).2 := (hn.map e.toMonoidHom).map (MonoidHom.snd _ _)
  rw [twistedMultiplier_crt cop r t bez]
  exact normalized_product_estimate hC hε (twistedMultiplier_crude _ _ _) (oddBound _ _ hnk _)

/-- A single majorant controls all coprime radii, twist values, and spatial frequencies. -/
theorem normalized_twistedMultiplier_all (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ q : ℕ, ∀ [NeZero q] (t n : ZMod q), IsUnit n → ∀ b : Fin 4 → ZMod q,
      ‖twistedMultiplier q t n b‖ / (q:ℝ)^4 ≤ C*((ordProj[2] q:ℕ):ℝ)^(1/4:ℝ)*(q:ℝ)^(-5/4+ε) := by
  obtain ⟨C,hC,bounds⟩ := normalized_twistedMultiplier_odd_eps ε hε
  refine ⟨4*C, by positivity, ?_⟩
  intro q inst t n hn b
  let m := ordProj[2] q
  let k := ordCompl[2] q
  let : NeZero m := ⟨(Nat.ordProj_pos q 2).ne'⟩
  let : NeZero k := ⟨(Nat.ordCompl_pos 2 (NeZero.ne q)).ne'⟩
  have hk : Nat.Coprime 2 k := Nat.coprime_ordCompl Nat.prime_two (NeZero.ne q)
  have cop : Nat.Coprime m k := hk.pow_left _
  have combined (q' : ℕ) [NeZero q'] (eq : q' = m*k) (T N : ZMod q') (hN : IsUnit N)
      (B : Fin 4 → ZMod q') :
      ‖twistedMultiplier q' T N B‖ / (q':ℝ)^4 ≤ (4*C)*(m:ℝ)^(1/4:ℝ)*(q':ℝ)^(-5/4+ε) := by
    subst q'
    exact twisted_product_bound cop hC.le hε.le (bounds k hk.odd_of_left) T N hN B
  exact combined q (Nat.ordProj_mul_ordCompl_eq_self q 2).symm t n hn b

end OMA.DaviesGauss

end

/- Source module RadiusTail. -/
section

namespace OMA.DaviesGauss

open Finset Filter
open scoped Topology

/-- Absolute normalized coefficient with its inverse-interval Fourier completion cost. -/
noncomputable def logRadiusTerm (p q : ℕ) (t : ZMod q) (b : Fin 4 → ZMod q) : ℝ :=
  if h : q=0 then 0 else
    letI : NeZero q := ⟨h⟩
    (1+Real.log q)*(‖twistedMultiplier q t ((p:ZMod q)^2) b‖/(q:ℝ)^4)

theorem sum_radius_bound : ∃ C > (0:ℝ), ∀ (p : ℕ) [Fact p.Prime],
    Odd p → ∀ (S : Finset ℕ), (∀ q ∈ S, 0 < q ∧ q ≤ p) →
    ∀ (t : ∀ q : ℕ, ZMod q) (b : ∀ q : ℕ, Fin 4 → ZMod q),
      (∑ q ∈ S, logRadiusTerm p q (t q) (b q)) ≤
        (∑ q ∈ S, C*logWeight q) + 17*(p:ℝ)^(-15/16:ℝ) := by
  obtain ⟨C,hC,coeff⟩ := normalized_twistedMultiplier_all (1/16:ℝ) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro p _ hodd S hS t b
  let E : ℝ := 17*(p:ℝ)^(-15/16:ℝ)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  calc
    _ ≤ ∑ q ∈ S, (C*logWeight q + if q=p then E else 0) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hq0,hqp⟩ := hS q hq
      let : NeZero q := ⟨hq0.ne'⟩
      rw [logRadiusTerm, dif_neg hq0.ne']
      have hlog : 0 ≤ 1+Real.log q := by positivity
      by_cases e : q=p
      · subst q
        rw [if_pos rfl]
        have h := mul_le_mul_of_nonneg_left (twistedMultiplier_prime_radius_bound p hodd (t p) (b p)) hlog
        rw [← div_eq_mul_inv] at h
        have hW : 0 ≤ C*logWeight p := by unfold logWeight; positivity
        exact (h.trans (prime_log_error p hq0)).trans (le_add_of_nonneg_left hW)
      · rw [if_neg e, add_zero]
        have h := coeff q (t q) ((p:ZMod q)^2)
          (radius_unit_below Fact.out hq0 (lt_of_le_of_ne hqp e)) (b q)
        exact (mul_le_mul_of_nonneg_left h hlog).trans_eq (by unfold logWeight; ring)
    _ ≤ _ := by
      rw [sum_add_distrib]
      refine add_le_add le_rfl ?_
      change (∑ q ∈ S, if q=p then E else 0) ≤ E
      by_cases hpS : p ∈ S <;> simp [hpS,hE]

/-- At the prime radius squared and Farey order p, every finite collection of sufficiently
large denominators has small total completed coefficient, uniformly in all inverse twists. -/
theorem uniform_prime_radius_tail (δ : ℝ) (hδ : 0 < δ) :
    ∃ Q : ℕ, 0<Q ∧ ∀ (p : ℕ) [Fact p.Prime], Odd p → Q ≤ p →
      ∀ (S : Finset ℕ), (∀ q ∈ S, Q ≤ q ∧ q ≤ p) →
      ∀ (t : ∀ q : ℕ, ZMod q) (b : ∀ q : ℕ, Fin 4 → ZMod q),
        (∑ q ∈ S, logRadiusTerm p q (t q) (b q)) < δ := by
  obtain ⟨C,_,bound⟩ := sum_radius_bound
  obtain ⟨Q,hQ,tail⟩ := finite_logWeight_tail C (δ/2) (by linarith)
  have van : Tendsto (fun p : ℕ => 17*(p:ℝ)^(-15/16:ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<15/16)).comp tendsto_natCast_atTop_atTop
    convert (tendsto_const_nhds (x:=(17:ℝ))).mul h using 1 <;> norm_num
  obtain ⟨P,hP⟩ := eventually_atTop.mp (van.eventually_lt_const (show 0<δ/2 by linarith))
  refine ⟨max Q P, lt_of_lt_of_le hQ (le_max_left _ _), ?_⟩
  intro p _ ho hp S hs t b
  have qs (q) (hq : q ∈ S) := (le_max_left Q P).trans (hs q hq).1
  have H := bound p ho S (fun q hq => ⟨hQ.trans_le (qs q hq), (hs q hq).2⟩) t b
  exact H.trans_lt (by linarith [tail S qs, hP p ((le_max_right Q P).trans hp)])

end OMA.DaviesGauss

end

/- Source module SignedHarmonic. -/
section

namespace OMA.DaviesGauss

open Finset

private def signedIndex {q : ℕ} (k : ZMod q) : Bool × ℕ :=
  (decide (k.valMinAbs < 0), k.valMinAbs.natAbs)

private theorem signedIndex_injective (q : ℕ) : Function.Injective (signedIndex (q := q)) := by
  intro k l eq
  have hsign : decide (k.valMinAbs < 0) = decide (l.valMinAbs < 0) := congrArg Prod.fst eq
  have hmag : k.valMinAbs.natAbs = l.valMinAbs.natAbs := congrArg Prod.snd eq
  apply ZMod.valMinAbs_inj.mp
  rcases Int.natAbs_eq_natAbs_iff.mp hmag with same | opposite
  · exact same
  · have dirs : k.valMinAbs < 0 ↔ l.valMinAbs < 0 := by simpa using hsign
    omega

private theorem signed_harmonic_le (q M : ℕ) [NeZero q] (hM : q/2 ≤ M) :
    (∑ k ∈ univ.erase (0:ZMod q), (2*(k.valMinAbs.natAbs:ℝ))⁻¹) ≤ (harmonic M:ℝ) := by
  let S := univ.erase (0:ZMod q)
  let R := (univ : Finset Bool) ×ˢ Icc 1 M
  let w (z : Bool × ℕ) : ℝ := (2*(z.2:ℝ))⁻¹
  have subset : S.image signedIndex ⊆ R := by
    rintro z hz
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
    have hn : k.valMinAbs ≠ 0 := (ZMod.valMinAbs_eq_zero k).not.mpr (mem_erase.mp hk).1
    exact mem_product.mpr ⟨mem_univ _, mem_Icc.mpr
      ⟨Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn), k.natAbs_valMinAbs_le.trans hM⟩⟩
  change ∑ k ∈ S, w (signedIndex k) ≤ _
  calc
    _ = ∑ z ∈ S.image signedIndex, w z := (sum_image (fun _ _ _ _ h => signedIndex_injective q h)).symm
    _ ≤ ∑ z ∈ R, w z := sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => by
      dsimp [w]; positivity)
    _ = (harmonic M:ℝ) := by
      rw [Finset.sum_product]
      simp only [w, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat,
        harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_inv_rev]
      ring

theorem signed_harmonic_log (q : ℕ) [NeZero q] :
    (∑ k ∈ univ.erase (0:ZMod q), (2*(k.valMinAbs.natAbs:ℝ))⁻¹) ≤ 1 + Real.log q :=
  (signed_harmonic_le q q (Nat.div_le_self _ _)).trans (harmonic_le_one_add_log q)

end OMA.DaviesGauss

end

/- Source module IntervalCompletion. -/
section

open Finset

namespace OMA.DaviesCompletion

variable {q : ℕ} [NeZero q]

noncomputable def intervalWeight (a : ZMod q) (L : ℕ) (y : ZMod q) : ℂ :=
  ∑ j ∈ range L, if y=a+j then 1 else 0

noncomputable def intervalCoeff (a : ZMod q) (L : ℕ) (k : ZMod q) : ℂ :=
  (q:ℂ)⁻¹ * ∑ j ∈ range L, ZMod.stdAddChar (k*(a+(j : ZMod q)))

private theorem orthog (t : ZMod q) : ∑ k : ZMod q, ZMod.stdAddChar (t*k) =
    if t=0 then (q:ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)

theorem interval_expand (a : ZMod q) (L : ℕ) (y : ZMod q) :
    intervalWeight a L y = ∑ k, intervalCoeff a L k * ZMod.stdAddChar (-k*y) := by
  simp only [intervalWeight,intervalCoeff,mul_assoc, ← Finset.mul_sum]
  simp only [Finset.sum_mul, ← AddChar.map_add_eq_mul]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [show ∀ k : ZMod q, k*(a+(j:ZMod q))+ -k*y = (a+(j:ZMod q)-y)*k by intro k; ring]
  rw [orthog]
  by_cases eq : y=a+j
  · simp [eq,NeZero.ne q]
  · simp [eq,sub_ne_zero.mpr (Ne.symm eq)]

/-- The distance from a cyclic character to 1 controls the signed least representative. -/
theorem chord_lower (k : ZMod q) :
    4*(k.valMinAbs.natAbs:ℝ)/q ≤ ‖ZMod.stdAddChar k-1‖ := by
  let z := k.valMinAbs
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hzabs : |(z:ℝ)|=(z.natAbs:ℝ) := by
    rw [← Int.cast_abs]
    rw [← Int.natCast_natAbs, Int.cast_natCast]
  have hz : |(z:ℝ)| ≤ (q:ℝ)/2 := by
    rw [hzabs]
    have h := k.natAbs_valMinAbs_le
    have hn : 2*z.natAbs ≤ q := by dsimp [z]; omega
    exact (le_div_iff₀ (by norm_num)).2 (by exact_mod_cast (by omega : z.natAbs*2≤q))
  let x : ℝ := Real.pi*(z:ℝ)/q
  have hax : |x| = Real.pi * |(z:ℝ)| / q := by simp [x, abs_div, abs_mul, abs_of_pos Real.pi_pos]
  have hang : |x| ≤ Real.pi/2 := by
    rw [hax, div_le_iff₀ hq]
    nlinarith [mul_le_mul_of_nonneg_left hz Real.pi_pos.le]
  have hchar : ZMod.stdAddChar k = Complex.exp (Complex.I*(2*x : ℝ)) := by
    rw [← k.coe_valMinAbs, ZMod.stdAddChar_coe]
    congr 1
    dsimp [x,z]
    push_cast
    ring
  rw [hchar, Complex.norm_exp_I_mul_ofReal_sub_one]
  have h := Real.mul_abs_le_abs_sin hang
  rw [hax] at h
  have hiden : 2 / Real.pi * (Real.pi * |(z:ℝ)| / q) = 2 * |(z:ℝ)|/q := by field_simp
  rw [hiden] at h
  rw [hzabs] at h
  simp only [mul_div_cancel_left₀ x (by norm_num : (2:ℝ)≠0), Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  change 4*(z.natAbs:ℝ)/q ≤ 2*|Real.sin x|
  calc _ = 2*(2*(z.natAbs:ℝ)/q) := by ring
       _ ≤ _ := by linarith

theorem intervalCoeff_nonzero (a : ZMod q) (L : ℕ) {k : ZMod q} (hk : k≠0) :
    ‖intervalCoeff a L k‖ ≤ (2*(k.valMinAbs.natAbs:ℝ))⁻¹ := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hn : 0 < (k.valMinAbs.natAbs:ℝ) := by
    have hn : k.valMinAbs ≠ 0 := by simpa using hk
    exact_mod_cast Int.natAbs_pos.mpr hn
  let w := ZMod.stdAddChar k
  have hw : ‖w‖=1 := Circle.norm_coe _
  have repr : intervalCoeff a L k = (q:ℂ)⁻¹ * ZMod.stdAddChar (k*a) * ∑ j ∈ range L, w^j := by
    rw [intervalCoeff, mul_assoc]
    apply congrArg ((q:ℂ)⁻¹ * ·)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_add, AddChar.map_add_eq_mul]
    congr 1
    simpa [w,nsmul_eq_mul,mul_comm] using (ZMod.stdAddChar (N:=q)).map_nsmul_eq_pow j k
  have dist := chord_lower k
  have pos : 0 < ‖w-1‖ := (div_pos (by positivity) hq).trans_le dist
  have geom : ‖∑ j ∈ range L, w^j‖ * ‖w-1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    have bound := norm_sub_le (w^L) (1:ℂ)
    simpa [norm_pow, hw, one_add_one_eq_two] using bound
  have small : (4*(k.valMinAbs.natAbs:ℝ)/q) * ‖∑ j ∈ range L, w^j‖ ≤ 2 :=
    (mul_le_mul_of_nonneg_right dist (norm_nonneg _)).trans (by simpa [mul_comm] using geom)
  rw [repr,norm_mul,norm_mul,norm_inv,Complex.norm_natCast,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]
  rw [← div_eq_inv_mul,inv_eq_one_div,div_le_div_iff₀ hq (by positivity)]
  field_simp at small
  nlinarith

theorem intervalCoeff_zero (a : ZMod q) (L : ℕ) (hL : L≤q) :
    ‖intervalCoeff a L 0‖ ≤ 1 := by
  simp only [intervalCoeff, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, norm_mul, norm_inv, Complex.norm_natCast]
  rw [← div_eq_inv_mul, div_le_one (by exact_mod_cast NeZero.pos q)]
  exact_mod_cast hL

theorem intervalWeight_eq_ite (a : ZMod q) (L : ℕ) (hL : L≤q) (y : ZMod q) :
    intervalWeight a L y = if (y-a).val < L then 1 else 0 := by
  classical
  let j := (y-a).val
  have hrepr : y=a+(j:ZMod q) := by rw [show (j:ZMod q)=y-a by exact ZMod.natCast_zmod_val _]; ring
  have unique (i : ℕ) (hi : i<L) (eq : y=a+(i:ZMod q)) : i=j := by
    have e : (i:ZMod q)=(j:ZMod q) := add_left_cancel (eq.symm.trans hrepr)
    have h := congrArg ZMod.val e
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (hi.trans_le hL),
      Nat.mod_eq_of_lt (show j<q from (y-a).val_lt)] using h
  rw [intervalWeight]
  by_cases hj : j<L
  · rw [if_pos hj, Finset.sum_eq_single j]
    · simp [hrepr]
    · intro i hi hij
      exact if_neg (fun e => hij (unique i (mem_range.mp hi) e))
    · exact fun nh => (nh (mem_range.mpr hj)).elim
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro i hi
    apply if_neg
    intro e
    apply hj
    simpa [← unique i (mem_range.mp hi) e] using mem_range.mp hi

/-- Finite interval completion remains exact after pulling the interval back along any map. -/
theorem complete_interval_sum {ι : Type*} (s : Finset ι) (a : ZMod q) (L : ℕ)
    (v : ι → ZMod q) (f : ι → ℂ) :
    ∑ u ∈ s, intervalWeight a L (v u) * f u =
    ∑ k, intervalCoeff a L k * ∑ u ∈ s, ZMod.stdAddChar (-k*v u) * f u := by
  simp_rw [interval_expand, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end OMA.DaviesCompletion

end

/- Source module IncompleteGauss. -/
section

namespace OMA.DaviesGauss

open Finset OMA.DaviesCompletion

variable {q : ℕ} [NeZero q]

theorem intervalCoeff_l1 (a : ZMod q) (L : ℕ) (hL : L≤q) :
    ∑ k : ZMod q, ‖intervalCoeff a L k‖ ≤ 2+Real.log q := by
  rw [← Finset.sum_erase_add univ _ (mem_univ (0:ZMod q))]
  have nonzero := Finset.sum_le_sum (s:=univ.erase (0:ZMod q))
    (fun k hk => intervalCoeff_nonzero a L (mem_erase.mp hk).1)
  linarith [nonzero.trans (signed_harmonic_log q), intervalCoeff_zero a L hL]

noncomputable def intervalMultiplier (q : ℕ) [NeZero q] (a : ZMod q) (L : ℕ)
    (n : ZMod q) (b : Fin 4 → ZMod q) : ℂ :=
  ∑ s : (ZMod q)ˣ, intervalWeight a L (↑(s⁻¹):ZMod q) *
    (ZMod.stdAddChar (-(s:ZMod q)*n) * ∏ i : Fin 4, modComplete q s (b i))

theorem intervalMultiplier_expansion (a : ZMod q) (L : ℕ) (n : ZMod q) (b : Fin 4 → ZMod q) :
    intervalMultiplier q a L n b =
      ∑ k : ZMod q, intervalCoeff a L k * twistedMultiplier q (-k) n b :=
  complete_interval_sum univ a L (fun s : (ZMod q)ˣ => (↑(s⁻¹):ZMod q)) _

theorem intervalMultiplier_le_twist (a : ZMod q) (L : ℕ) (hL : L ≤ q)
    (n : ZMod q) (b : Fin 4 → ZMod q) : ∃ t : ZMod q, ‖intervalMultiplier q a L n b‖ ≤
      2*(1+Real.log q)*‖twistedMultiplier q t n b‖ := by
  obtain ⟨t,_,ht⟩ := Finset.exists_max_image univ
    (fun t : ZMod q => ‖twistedMultiplier q t n b‖) univ_nonempty
  refine ⟨t,?_⟩
  rw [intervalMultiplier_expansion]
  have hmass : (∑ k : ZMod q, ‖intervalCoeff a L k‖) ≤ 2 * (1+Real.log q) := by
    linarith [intervalCoeff_l1 a L hL, Real.log_natCast_nonneg q]
  calc
    _ ≤ ∑ k : ZMod q, ‖intervalCoeff a L k * twistedMultiplier q (-k) n b‖ := norm_sum_le _ _
    _ ≤ ∑ k : ZMod q, ‖intervalCoeff a L k‖ * ‖twistedMultiplier q t n b‖ := by
      apply sum_le_sum
      intro k _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ht (-k) (mem_univ _)) (norm_nonneg _)
    _ = _ := Finset.sum_mul .. |>.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hmass (norm_nonneg _)

noncomputable def intervalRadiusTerm (p q : ℕ) (a : ZMod q) (L : ℕ) (b : Fin 4 → ZMod q) : ℝ :=
  if h : q=0 then 0 else
    letI : NeZero q := ⟨h⟩
    ‖intervalMultiplier q a L ((p:ZMod q)^2) b‖/(q:ℝ)^4

/-- The actual incomplete four-square sums over inverse-residue intervals have a
uniform vanishing denominator tail at prime radius. -/
theorem uniform_incomplete_prime_radius_tail (δ : ℝ) (hδ : 0 < δ) :
    ∃ Q : ℕ, 0<Q ∧ ∀ (p : ℕ) [Fact p.Prime], Odd p → Q ≤ p →
      ∀ (S : Finset ℕ), (∀ q ∈ S, Q ≤ q ∧ q ≤ p) →
      ∀ (a : ∀ q : ℕ, ZMod q) (L : ℕ → ℕ) (b : ∀ q : ℕ, Fin 4 → ZMod q),
        (∀ q ∈ S, L q ≤ q) → (∑ q ∈ S, intervalRadiusTerm p q (a q) (L q) (b q)) < δ := by
  obtain ⟨Q,hQ,tail⟩ := uniform_prime_radius_tail (δ/2) (by linarith)
  refine ⟨Q,hQ,?_⟩
  intro p _ ho hp S hs a L b hL
  have choice (q : ℕ) : ∃ t : ZMod q, q∈S →
      intervalRadiusTerm p q (a q) (L q) (b q) ≤ 2*logRadiusTerm p q t (b q) := by
    by_cases hq : q∈S
    · have hpos : 0<q := hQ.trans_le (hs q hq).1
      let : NeZero q := ⟨hpos.ne'⟩
      obtain ⟨t,ht⟩ := intervalMultiplier_le_twist (a q) (L q) (hL q hq) ((p:ZMod q)^2) (b q)
      refine ⟨t,fun _ => ?_⟩
      rw [intervalRadiusTerm, logRadiusTerm, dif_neg hpos.ne', dif_neg hpos.ne']
      calc
        _ ≤ _ := div_le_div_of_nonneg_right ht (by positivity : 0 ≤ (q:ℝ)^4)
        _ = _ := by ring
    · exact ⟨0,fun h => (hq h).elim⟩
  choose t ht using choice
  have estimated := Finset.sum_le_sum (s:=S) ht
  rw [← Finset.mul_sum] at estimated
  have small := tail p ho hp S hs t b
  linarith

end OMA.DaviesGauss

end

/- Source module IntervalPeak. -/
section

namespace OMA.DaviesAssembly

open Finset OMA.DaviesGauss

abbrev IntervalData (q : ℕ) := ZMod q × Fin (q+1) × (Fin 4 → ZMod q)

noncomputable def maximizingData (p q : ℕ) : IntervalData q :=
  if h : q=0 then default else
    letI : NeZero q := ⟨h⟩
    Classical.choose (Finset.exists_max_image (univ : Finset (IntervalData q))
      (fun D => intervalRadiusTerm p q D.1 D.2.1.val D.2.2) univ_nonempty)

noncomputable def intervalPeak (p q : ℕ) : ℝ :=
  let D := maximizingData p q
  intervalRadiusTerm p q D.1 D.2.1.val D.2.2

theorem intervalPeak_nonneg (p q : ℕ) : 0 ≤ intervalPeak p q := by
  by_cases hz : q=0
  · simp only [intervalPeak,intervalRadiusTerm,dif_pos hz,le_refl]
  · simp only [intervalPeak,intervalRadiusTerm,dif_neg hz]
    positivity

theorem intervalRadiusTerm_le_peak (p q : ℕ) [NeZero q] (a : ZMod q) (L : ℕ)
    (hL : L ≤ q) (b : Fin 4 → ZMod q) :
    intervalRadiusTerm p q a L b ≤ intervalPeak p q := by
  let S := (univ : Finset (IntervalData q))
  let f := fun D : IntervalData q => intervalRadiusTerm p q D.1 D.2.1.val D.2.2
  let H := Finset.exists_max_image S f univ_nonempty
  change _ ≤ f (maximizingData p q)
  rw [maximizingData, dif_neg (NeZero.ne q)]
  exact (Classical.choose_spec H).2 (a,⟨L,Nat.lt_succ_of_le hL⟩,b) (mem_univ _)

theorem intervalPeak_tail (δ : ℝ) (hδ : 0<δ) :
    ∃ Q : ℕ, 0<Q ∧ ∀ (p : ℕ) [Fact p.Prime], Odd p → Q ≤ p →
      ∀ S : Finset ℕ, (∀ q ∈ S, Q ≤ q ∧ q ≤ p) → (∑ q ∈ S, intervalPeak p q) < δ := by
  obtain ⟨Q,hQ,tail⟩ := uniform_incomplete_prime_radius_tail δ hδ
  refine ⟨Q,hQ,?_⟩
  intro p _ hodd hP S hS
  exact tail p hodd hP S hS (fun q => (maximizingData p q).1) (fun q => (maximizingData p q).2.1.val)
    (fun q => (maximizingData p q).2.2) (fun q _ => Nat.le_of_lt_succ (maximizingData p q).2.1.isLt)

/-- A bound on the total coefficient mass, independent of the chosen prime and the cutoff. -/
theorem intervalPeak_total :
    ∃ K > (0:ℝ), ∀ (p : ℕ) [Fact p.Prime], Odd p →
    ∀ S : Finset ℕ, (∀ q ∈ S, 0 < q ∧ q ≤ p) → ∑ q ∈ S, intervalPeak p q ≤ K := by
  obtain ⟨C,hC,bound⟩ := sum_radius_bound
  let T := ∑' q : ℕ, logWeight q
  have hT : 0≤T := tsum_nonneg (fun q => by unfold logWeight; positivity)
  refine ⟨2*(C*T+17), by positivity, ?_⟩
  intro p _ hodd S hS
  let b := fun q : ℕ => (maximizingData p q).2.2
  have chooseT (q : ℕ) : ∃ t : ZMod q, q∈S → intervalPeak p q ≤ 2*logRadiusTerm p q t (b q) := by
    by_cases hq : q∈S
    · have hpos := (hS q hq).1
      let : NeZero q := ⟨hpos.ne'⟩
      let D := maximizingData p q
      obtain ⟨t,ht⟩ := intervalMultiplier_le_twist D.1 D.2.1.val (Nat.le_of_lt_succ D.2.1.isLt)
        ((p:ZMod q)^2) D.2.2
      refine ⟨t,fun _ => ?_⟩
      simp only [intervalPeak,intervalRadiusTerm,logRadiusTerm,dif_neg hpos.ne']
      exact (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ (q:ℝ)^4)).trans_eq (by dsimp [D,b]; ring)
    · exact ⟨0, fun H => (hq H).elim⟩
  choose t ht using chooseT
  have est := Finset.sum_le_sum (s:=S) ht
  rw [← Finset.mul_sum] at est
  have total := bound p hodd S hS t b
  rw [← Finset.mul_sum] at total
  have part : (∑ q ∈ S, logWeight q) ≤ T :=
    summable_logWeight.sum_le_tsum S (fun q _ => by unfold logWeight; positivity)
  have pp : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have ep := Real.rpow_le_one_of_one_le_of_nonpos pp (by norm_num : (-15/16:ℝ) ≤ 0)
  linarith [mul_le_mul_of_nonneg_left part hC.le]

end OMA.DaviesAssembly

end

/- Source module PeakSeries. -/
section

namespace OMA.DaviesAssembly

open OMA.DaviesGauss

theorem peak_series_bound (p q : ℕ) [NeZero q] (a : ZMod q) (L : ℕ) (hL : L≤q)
    (D : (Fin 4 → ℤ) → ℂ) (hD : Summable fun k => ‖D k‖) :
    ‖∑' k : Fin 4 → ℤ, intervalMultiplier q a L ((p:ZMod q)^2) (fun i => (k i:ZMod q))*D k‖ ≤
      (intervalPeak p q*(q:ℝ)^4) * ∑' k, ‖D k‖ := by
  let B := intervalPeak p q*(q:ℝ)^4
  let W := fun k : Fin 4 → ℤ => intervalMultiplier q a L ((p:ZMod q)^2) (fun i => (k i:ZMod q))
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have bound (k : Fin 4 → ℤ) : ‖W k*D k‖ ≤ B*‖D k‖ := by
    have h := intervalRadiusTerm_le_peak p q a L hL (fun i => (k i:ZMod q))
    rw [intervalRadiusTerm,dif_neg (NeZero.ne q)] at h
    have hW : ‖W k‖ ≤ B := (div_le_iff₀ (pow_pos hq 4)).mp h
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hW (norm_nonneg _)
  have major : Summable (fun k => B*‖D k‖) := hD.mul_left B
  have hm := major.of_nonneg_of_le (fun k => norm_nonneg (W k*D k)) bound
  calc
    _ ≤ ∑' k, ‖W k*D k‖ := norm_tsum_le_tsum_norm hm
    _ ≤ ∑' k, B*‖D k‖ := hm.tsum_le_tsum bound major
    _ = _ := tsum_mul_left

end OMA.DaviesAssembly

end

/- Source module FiniteTheta. -/
section

namespace OMA.DaviesTheta

open Finset AddCircle MeasureTheory

/-- A finite one-dimensional theta polynomial with a prescribed degree and coefficient. -/
noncomputable def thetaSum {I : Type*} [Fintype I] (deg : I → ℤ) (w : I → ℂ)
    (α : UnitAddCircle) : ℂ := ∑ t : I, w t*fourier (deg t) α

private theorem product_modes {I : Type*} (s : Finset I) (k : I → ℤ) (α : UnitAddCircle) :
    ∏ i ∈ s, fourier (k i) α = fourier (∑ i ∈ s, k i) α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty,fourier_zero]
  | insert a s ha ih => rw [prod_insert ha,sum_insert ha,ih,fourier_add]

/-- Orthogonality selects the vectors whose total degree is the required integer.
The formula allows arbitrary finite support, complex coordinate weights, and any dimension. -/
theorem theta_product_coefficient {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] (deg : I → ℤ)
    (w : J → I → ℂ) (N : ℤ) :
    fourierCoeff (fun α : UnitAddCircle => ∏ i : J, thetaSum deg (w i) α) N =
      ∑ x ∈ univ.filter (fun x : J → I => ∑ i, deg (x i)=N), ∏ i, w i (x i) := by
  classical
  let E (x : J → I) (α : UnitAddCircle) := (∏ i, w i (x i))*fourier (∑ i, deg (x i)) α
  have expand : (fun α : UnitAddCircle => ∏ i : J, thetaSum deg (w i) α) = ∑ x : J → I, E x := by
    funext α
    simp only [thetaSum, Finset.sum_apply]
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro x _
    rw [prod_mul_distrib,product_modes]
  have integrable (x : J → I) : Integrable (E x) haarAddCircle :=
    (continuous_const.mul (fourier (∑ i, deg (x i))).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [expand,fourierCoeff.sum univ E (fun x _ => integrable x),Finset.sum_apply,sum_filter]
  apply sum_congr rfl
  intro x _
  dsimp only [E]
  rw [fourierCoeff.const_mul, fourierCoeff_fourier]
  by_cases h : ∑ i, deg (x i)=N <;> simp [Pi.single_apply,h,eq_comm]

end OMA.DaviesTheta

end

/- Source module JacobiShell. -/
section

/-! The quaternion shell formula is taken from Yordan’s checked Tunnell even-twist proof (3112a07). The binary shell formula follows TheWaler’s checked Gauss circle floor formula. The divisor bound follows zarnab’s checked Erdős 821 divisor estimate (323fe03). -/
section

/- Integral quaternion norm shells, rotations, and the weight on a coordinate. -/

namespace TunnellQuaternion

open Finset Quaternion

abbrev QInt := Quaternion ℤ

lemma normSq_mk (a b c d : ℤ) : Quaternion.normSq (⟨a,b,c,d⟩:QInt) = a^2+b^2+c^2+d^2 := Quaternion.normSq_def' _

abbrev coordsEquiv := Quaternion.equivProd ℤ

noncomputable def quatShell (N : ℕ) : Finset QInt :=
  let I := Icc (-(N:ℤ)) (N:ℤ)
  ((I ×ˢ (I ×ˢ (I ×ˢ I))).map coordsEquiv.symm.toEmbedding).filter (fun q => Quaternion.normSq q=N)

@[simp] lemma mem_quatShell {q : QInt} {N : ℕ} : q ∈ quatShell N ↔ Quaternion.normSq q=N := by
  simp only [quatShell,mem_filter,mem_map_equiv]
  refine ⟨And.right,fun hn => ⟨?_,hn⟩⟩
  rw [Quaternion.normSq_def'] at hn
  obtain ⟨a,b,c,d⟩ := q
  change a^2+b^2+c^2+d^2 = (N:ℤ) at hn
  simp only [mem_product,mem_Icc]
  change (- (N:ℤ) ≤ a ∧ a ≤ N) ∧ (- (N:ℤ) ≤ b ∧ b ≤ N) ∧
    (- (N:ℤ) ≤ c ∧ c ≤ N) ∧ - (N:ℤ) ≤ d ∧ d ≤ N
  have hb (x : ℤ) (h : x^2 ≤ N) : -(N:ℤ) ≤ x ∧ x ≤ N := by
    constructor <;> by_contra! he
    · have := mul_nonneg_of_nonpos_of_nonpos (by omega : x ≤ 0) (by omega : x+1 ≤ 0)
      nlinarith
    · have := mul_nonneg (by omega : 0 ≤ x) (by omega : 0 ≤ x-1)
      nlinarith
  exact ⟨hb _ (by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d]),
    hb _ (by nlinarith [sq_nonneg a,sq_nonneg c,sq_nonneg d]),
    hb _ (by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg d]),
    hb _ (by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c])⟩

end TunnellQuaternion

end

section

/- Explicit splitting of the Hamilton quaternion algebra at odd primes. -/

namespace TunnellQuaternion

open Matrix Quaternion

variable {K : Type*} [Field K]

def matrixOf (a b : K) (x : Quaternion K) : Matrix (Fin 2) (Fin 2) K :=
  !![x.re + a*x.imJ + b*x.imK, x.imI+b*x.imJ-a*x.imK;
     -x.imI+b*x.imJ-a*x.imK, x.re-a*x.imJ-b*x.imK]

def splitHom (a b : K) (hab : a^2+b^2 = -1) : Quaternion K →+* Matrix (Fin 2) (Fin 2) K where
  toFun := matrixOf a b
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp [matrixOf]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [matrixOf]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [matrixOf] <;> ring
  map_mul' x y := by
    have hb : b^2= -1-a^2 := by linear_combination hab
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixOf,Matrix.mul_apply,Fin.sum_univ_two] <;> ring_nf <;> rw [hb] <;> ring

lemma split_det (a b : K) (hab : a^2+b^2 = -1) (x : Quaternion K) :
    (splitHom a b hab x).det = normSq x := by
  change (matrixOf a b x).det = _
  simp [Matrix.det_fin_two,matrixOf,normSq_def']
  linear_combination -(x.imJ^2+x.imK^2)*hab

lemma split_trace (a b : K) (hab : a^2+b^2 = -1) (x : Quaternion K) :
    (splitHom a b hab x).trace = 2*x.re := by
  change (matrixOf a b x).trace = _
  simp [Matrix.trace_fin_two,matrixOf]
  ring

lemma split_star (a b : K) (hab : a^2+b^2 = -1) (x : Quaternion K) :
    splitHom a b hab (star x) = (splitHom a b hab x).adjugate := by
  change matrixOf a b (star x) = (matrixOf a b x).adjugate
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixOf] <;> ring

def quaternionOf (a b : K) (m : Matrix (Fin 2) (Fin 2) K) : Quaternion K :=
  ⟨(m 0 0+m 1 1)/2,(m 0 1-m 1 0)/2,
    -(a*(m 0 0-m 1 1) + b*(m 0 1+m 1 0))/2,
    -(b*(m 0 0-m 1 1) - a*(m 0 1+m 1 0))/2⟩

lemma split_iso (a b : K) (hab : a^2+b^2 = -1) (htwo : (2:K) ≠ 0) :
    Function.Bijective (splitHom a b hab) := by
  have hb : b^2 = -1-a^2 := by linear_combination hab
  have left : Function.LeftInverse (quaternionOf a b) (splitHom a b hab) := by
    intro x
    change quaternionOf a b (matrixOf a b x) = x
    ext <;> dsimp [matrixOf,quaternionOf] <;> field_simp <;> ring_nf <;> rw [hb] <;> ring
  have right : Function.RightInverse (quaternionOf a b) (splitHom a b hab) := by
    intro M
    change matrixOf a b (quaternionOf a b M) = M
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp [matrixOf,quaternionOf] <;> field_simp <;> ring_nf <;> rw [hb] <;> ring
  exact ⟨left.injective,right.surjective⟩

lemma exists_splitting (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ a b : ZMod p, a^2+b^2 = -1 ∧ (2:ZMod p) ≠ 0 := by
  obtain ⟨a,b,ha,hb,h⟩ := Nat.sq_add_sq_zmodEq p (-1)
  refine ⟨a,b,?_,?_⟩
  · exact_mod_cast ((ZMod.intCast_eq_intCast_iff _ _ _).mpr h)
  · intro he
    have hh := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
    have := (Nat.dvd_prime Nat.prime_two).mp hh
    have := (Fact.out : p.Prime).ne_one
    tauto

end TunnellQuaternion

end

section

/- Projective lines and rank-one quaternion reductions modulo an odd prime. -/

namespace TunnellQuaternion

open Matrix

variable {K : Type*} [Field K]
abbrev M2 (K : Type*) := Matrix (Fin 2) (Fin 2) K
abbrev V2 (K : Type*) := Fin 2 → K

def inLine (l : Option K) (M : M2 K) : Prop :=
  match l with
  | none => ∀ j, M 0 j = 0
  | some r => ∀ j, M 1 j = r*M 0 j

def direction (l : Option K) : V2 K := match l with
  | none => ![0,1]
  | some r => ![1,r]

def rowOf (l : Option K) (M : M2 K) : V2 K := match l with
  | none => M 1
  | some _ => M 0

lemma line_factored {l : Option K} {M : M2 K} (h : inLine l M) :
    vecMulVec (direction l) (rowOf l M) = M := by
  ext i j
  cases l <;> fin_cases i <;> fin_cases j <;> simp_all [inLine,rowOf,direction,vecMulVec]

lemma line_mul {l : Option K} {M : M2 K} (h : inLine l M) (B : M2 K) :
    inLine l (M*B) := by
  cases l with
  | none => change ∀ j, M 0 j = 0 at h; intro j; simp [Matrix.mul_apply,h]
  | some r =>
    intro j
    change ∀ j, M 1 j=r*M 0 j at h
    simp [Matrix.mul_apply,h,mul_assoc,mul_add]

lemma line_smul {l : Option K} {M : M2 K} (h : inLine l M) (t : K) :
    inLine l (t • M) := by
  cases l with
  | none => change ∀ j, M 0 j = 0 at h; intro j; simp [h]
  | some r => intro j; change ∀ j, M 1 j = r*M 0 j at h; simp [h,mul_left_comm]

lemma det_line {l : Option K} {M : M2 K} (h : inLine l M) : M.det=0 := by
  cases l <;> simp_all [inLine, Matrix.det_fin_two] <;> ring

lemma line_unique (M : M2 K) (h : M≠0) (hd : M.det=0) : ∃! l, inLine l M := by
  by_cases h0 : ∀ j, M 0 j=0
  · refine ⟨none,h0,?_⟩
    rintro (_|r) he
    · rfl
    · change ∀ j, M 1 j=r*M 0 j at he; exfalso; apply h; ext i j; fin_cases i <;> simp [h0,he]
  · obtain ⟨j,hj⟩ := not_forall.mp h0
    refine ⟨some (M 1 j/M 0 j),?_,?_⟩
    · intro k
      rw [div_mul_eq_mul_div,eq_div_iff hj]
      rw [Matrix.det_fin_two] at hd
      fin_cases j <;> fin_cases k
      · rfl
      · change M 1 1 * M 0 0 = M 1 0 * M 0 1; linear_combination hd
      · change M 1 0 * M 0 1 = M 1 1 * M 0 0; linear_combination -hd
      · rfl
    · rintro (_|r) he
      · exact False.elim (hj (he j))
      · congr 1
        exact (eq_div_iff hj).mpr (he j).symm

lemma adj_mul_zero_iff {l : Option K} {A : M2 K} (hA : A≠0)
    (hdl : inLine l A) (B : M2 K) : A.adjugate * B = 0 ↔ inLine l B := by
  by_cases hr : rowOf l A = 0
  · have := line_factored hdl
    rw [hr, Matrix.vecMulVec_zero] at this
    exact False.elim (hA this.symm)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hr
  rw [Matrix.adjugate_fin_two]
  cases l with
  | none =>
    change ∀ j, A 0 j=0 at hdl
    change A 1 i ≠ 0 at hi
    constructor
    · intro h j
      have h₀ := congrArg (fun M:M2 K => M 0 j) h
      have h₁ := congrArg (fun M:M2 K => M 1 j) h
      simp [Matrix.mul_apply,Fin.sum_univ_two,hdl] at h₀ h₁
      fin_cases i <;> grind
    · intro h; change ∀ j, B 0 j=0 at h; ext i j; fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_two,hdl,h]
  | some r =>
    change ∀ j, A 1 j=r*A 0 j at hdl
    change A 0 i ≠ 0 at hi
    constructor
    · intro h j
      have h₀ := congrArg (fun M:M2 K => M 0 j) h
      have h₁ := congrArg (fun M:M2 K => M 1 j) h
      simp [Matrix.mul_apply,Fin.sum_univ_two,hdl] at h₀ h₁
      fin_cases i
      · apply mul_left_cancel₀ hi
        change A 0 0 * B 1 j = A 0 0 * (r*B 0 j)
        linear_combination h₁
      · apply mul_left_cancel₀ hi
        change A 0 1 * B 1 j = A 0 1 * (r*B 0 j)
        linear_combination -h₀
    · intro h; change ∀ j, B 1 j=r*B 0 j at h
      ext i j; fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_two,hdl,h] <;> ring

end TunnellQuaternion

end

section

/- Descent of integral Hamilton quaternions inside specified right ideals modulo an odd prime. -/

namespace TunnellQuaternion

open Quaternion

def redFun (p : ℕ) (q : Quaternion ℤ) : Quaternion (ZMod p) := ⟨q.re,q.imI,q.imJ,q.imK⟩

def red (p : ℕ) : Quaternion ℤ →+* Quaternion (ZMod p) where
  toFun := redFun p
  map_add' x y := by apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add] <;> simp [redFun]
  map_mul' x y := by
    apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;> simp [redFun]
  map_zero' := by ext <;> simp [redFun]
  map_one' := by ext <;> simp [redFun]

lemma red_apply (p : ℕ) (x : Quaternion ℤ) : red p x = redFun p x := rfl

lemma red_star (p : ℕ) (x : Quaternion ℤ) : red p (star x) = star (red p x) := by
  change redFun p (star x) = star (redFun p x)
  apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star] <;> simp [redFun]

lemma red_norm (p : ℕ) (x : Quaternion ℤ) : ((normSq x:ℤ) : ZMod p) = normSq (red p x) := by
  rw [normSq_def',normSq_def']
  simp [red_apply,redFun]

lemma red_smul (p : ℕ) (t : ℤ) (x : Quaternion ℤ) :
    red p (t • x) = (t:ZMod p) • red p x := by
  change redFun p (t • x) = (t:ZMod p) • redFun p x
  apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul] <;> simp [redFun,smul_eq_mul]

lemma norm_smul (t : ℤ) (x : Quaternion ℤ) : normSq (t • x) = t^2*normSq x := by
  rw [← coe_mul_eq_smul, map_mul, normSq_coe]

lemma div_iff (m : ℕ) (q : Quaternion ℤ) : red m q = 0 ↔ ∃ v : Quaternion ℤ, q = (m:ℤ) • v := by
  constructor
  · intro h
    have hd (a : ℤ) (ha : (a:ZMod m)=0) : a=(m:ℤ)*(a/m) :=
      (Int.mul_ediv_cancel' (ZMod.intCast_zmod_eq_zero_iff_dvd a m |>.mp ha)).symm
    refine ⟨⟨q.re/m,q.imI/m,q.imJ/m,q.imK/m⟩,?_⟩
    cases q with | mk a b c d =>
      exact QuaternionAlgebra.ext (hd a (congrArg (fun q : Quaternion (ZMod m) => q.re) h)) (hd b (congrArg (fun q : Quaternion (ZMod m) => q.imI) h))
        (hd c (congrArg (fun q : Quaternion (ZMod m) => q.imJ) h)) (hd d (congrArg (fun q : Quaternion (ZMod m) => q.imK) h))
  · rintro ⟨v,rfl⟩
    rw [red_smul]; simp

def lift (m : ℕ) (x : Quaternion (ZMod m)) : Quaternion ℤ :=
  ⟨x.re.valMinAbs,x.imI.valMinAbs,x.imJ.valMinAbs,x.imK.valMinAbs⟩

@[simp] lemma red_lift (m : ℕ) (x : Quaternion (ZMod m)) : red m (lift m x)=x := by
  change redFun m (lift m x)=x
  apply QuaternionAlgebra.ext <;> dsimp only [redFun,lift] <;> simp

lemma norm_lift_lt {m : ℕ} [NeZero m] (hm : Odd m) (x : Quaternion (ZMod m)) :
    normSq (lift m x) < (m:ℤ)^2 := by
  have hn : 0<(m:ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have h (a : ZMod m) : 4*a.valMinAbs^2 < (m:ℤ)^2 := by
    obtain ⟨hl,hu⟩ := a.valMinAbs_mem_Ioc
    have hm' := hm
    rcases hm' with ⟨k,hk⟩
    have hu2 : a.valMinAbs*2 < (m:ℤ) := by omega
    nlinarith [mul_pos (sub_pos.mpr hu2) (by linarith [hl] : 0<(m:ℤ)+a.valMinAbs*2)]
  rw [normSq_def']
  dsimp only [lift]
  linarith [h x.re,h x.imI,h x.imJ,h x.imK]

lemma even_descent (x : Quaternion ℤ) (h : Even (normSq x)) :
    ∃ r : Quaternion ℤ, normSq r=2 ∧ red 2 (x*r)=0 := by
  let i : Quaternion ℤ := ⟨1,1,0,0⟩
  let j : Quaternion ℤ := ⟨1,0,1,0⟩
  let k : Quaternion ℤ := ⟨1,0,0,1⟩
  have ee : normSq (red 2 x)=0 := by rw [←red_norm]; exact h.intCast_zmod_two
  letI : DecidableEq (Quaternion (ZMod 2)) := (Quaternion.equivProd _).decidableEq
  have claim : ∀ w : Quaternion (ZMod 2), normSq w=0 →
      w*red 2 i=0 ∨ w*red 2 j=0 ∨ w*red 2 k=0 := by
    intro ⟨a,b,c,d⟩
    revert a b c d
    decide
  rcases claim _ ee with h|h|h
  · exact ⟨i,by decide, by simpa using h⟩
  · exact ⟨j,by decide, by simpa using h⟩
  · exact ⟨k,by decide, by simpa using h⟩

theorem find_generator {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (S : Set (Quaternion (ZMod p)))
    (hS : ∀ a ∈ S, ∀ b, a*b ∈ S)
    (hSc : ∀ (r : ZMod p) a, a ∈ S → r • a ∈ S)
    (hzero : ∀ a ∈ S, normSq a=0) (hne : ∃ a ∈ S, a≠0) :
    ∃ q : Quaternion ℤ, normSq q = p ∧ red p q ∈ S := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hodd := hp.odd_of_ne_two ho
  have initial : ∃ m : ℕ, 0 < m ∧ m < p ∧ ∃ x : Quaternion ℤ, normSq x = (m:ℤ)*p ∧ red p x ∈ S := by
    obtain ⟨a,ha,ha0⟩ := hne
    let x := lift p a
    have hr : red p x = a := red_lift p a
    have hd : (p:ℤ) ∣ normSq x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (by rw [red_norm,hr,hzero _ ha])
    obtain ⟨v,hv⟩ := hd
    have hx : 0 < normSq x := (normSq_nonneg (a:=x)).lt_of_ne' (normSq_ne_zero.mpr
      (fun he => ha0 (by rw [←hr,he,map_zero])))
    have hpos : 0 < v := pos_of_mul_pos_right (hv ▸ hx) (by positivity : (0:ℤ) ≤ p)
    have hlt := norm_lift_lt hodd a
    change normSq x < (p:ℤ)^2 at hlt
    refine ⟨v.toNat,by omega,?_,x,?_,hr ▸ ha⟩
    · rw [hv,sq] at hlt
      have := lt_of_mul_lt_mul_left hlt (by positivity : (0:ℤ) ≤ p)
      omega
    · rw [Int.toNat_of_nonneg hpos.le,hv,mul_comm]
  obtain ⟨m,⟨hm0,hmp,x,hx,hxs⟩,minimal⟩ := Nat.findX initial
  by_cases hm1 : m=1
  · subst m; exact ⟨x,by simpa using hx,hxs⟩
  have hm : 1 < m := by omega
  have hp0 : (0:ℤ) < p := by exact_mod_cast hp.pos
  have hm0' : (0:ℤ) < m := by exact_mod_cast hm0
  have preserve {d : ℕ} (hd : 0 < d) (hdp : d < p) {r y : Quaternion ℤ}
      (hy : x*r = (d:ℤ) • y) : red p y ∈ S := by
    have hd0 : (d:ZMod p)≠0 := fun hh =>
      have hh' := (ZMod.natCast_eq_zero_iff _ _).mp hh
      (Nat.not_dvd_of_pos_of_lt hd hdp) hh'
    have hs := hS _ hxs (red p r)
    rw [←map_mul,hy,red_smul] at hs
    have := hSc ((d:ZMod p)⁻¹) _ hs
    simpa [smul_smul,hd0] using this
  exfalso
  by_cases he : Even m
  · obtain ⟨u,hu⟩ := he
    have hx2 : Even (normSq x) := by rw [hx]; exact (by exact_mod_cast (show Even m from ⟨u,hu⟩) : Even (m:ℤ)).mul_right _
    obtain ⟨r,hr,hr0⟩ := even_descent x hx2
    obtain ⟨y,hy⟩ := (div_iff 2 _).mp hr0
    have hnorm := congrArg normSq hy
    rw [map_mul,hx,hr,norm_smul] at hnorm
    have hu' : (m:ℤ)=u+u := by exact_mod_cast hu
    refine minimal u (by omega) ⟨by omega,by omega,y,?_,preserve (d:=2) (by decide) (by omega) hy⟩
    norm_num at hnorm
    nlinarith [congrArg (fun k:ℤ => k*p) hu']
  · have hmOdd := Nat.not_even_iff_odd.mp he
    letI : NeZero m := ⟨hm0.ne'⟩
    let r := lift m (red m x)
    have hr : red m r = red m x := red_lift m _
    have hm_norm : ((normSq x:ℤ):ZMod m)=0 := by simp [hx]
    have hd : (m:ℤ) ∣ normSq r := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
      rw [red_norm,hr,←red_norm]; exact hm_norm)
    obtain ⟨u,hu⟩ := hd
    have hr0 : r≠0 := by
      intro hz
      have hz' : red m x=0 := by rw [←hr,hz,map_zero]
      obtain ⟨w,hw⟩ := (div_iff m x).mp hz'
      rw [hw,norm_smul] at hx
      have hdiv : (m:ℤ) ∣ p := ⟨normSq w,by
        apply mul_left_cancel₀ hm0'.ne' (b := (p:ℤ))
        nlinarith [hx]⟩
      have hdvd : m ∣ p := by exact_mod_cast hdiv
      rcases (Nat.dvd_prime hp).mp hdvd with ee|ee <;> omega
    have hupos : 0 < u := pos_of_mul_pos_right (hu ▸ (normSq_nonneg (a:=r)).lt_of_ne' (normSq_ne_zero.mpr hr0)) hm0'.le
    have hless := norm_lift_lt hmOdd (red m x)
    change normSq r < (m:ℤ)^2 at hless
    rw [hu,sq] at hless
    have huLt := lt_of_mul_lt_mul_left hless hm0'.le
    have hz : red m (x*star r)=0 := by
      rw [map_mul,red_star,hr,self_mul_star,←red_norm,hm_norm,coe_zero]
    obtain ⟨y,hy⟩ := (div_iff m _).mp hz
    have hnorm := congrArg normSq hy
    rw [map_mul,normSq_star,norm_smul,hx,hu] at hnorm
    refine minimal u.toNat (by omega) ⟨by omega,by omega,y,?_,preserve hm0 hmp hy⟩
    rw [Int.toNat_of_nonneg hupos.le]
    apply mul_left_cancel₀ (pow_ne_zero 2 hm0'.ne') (b := normSq y)
    linear_combination -hnorm

end TunnellQuaternion

end

section

namespace TunnellEigenlines

open Matrix

abbrev Mat (p : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod p)

def invariant {p : ℕ} (W : Mat p) : Option (ZMod p) → Prop
  | none => W 0 1 = 0
  | some r => W 1 0 + W 1 1 * r = r * (W 0 0 + W 0 1 * r)

instance {p : ℕ} [NeZero p] (W : Mat p) (l : Option (ZMod p)) : Decidable (invariant W l) := by
  cases l <;> unfold invariant <;> infer_instance

end TunnellEigenlines

end

section

/- Norm-prime right divisors parameterized by the projective line at an odd prime. -/

namespace TunnellQuaternion

open Matrix Quaternion

variable {p : ℕ} [Fact p.Prime]

structure Model (p : ℕ) where
  f : Quaternion (ZMod p) ≃+* M2 (ZMod p)
  det (x) : (f x).det=normSq x
  trace (x) : (f x).trace=2*x.re
  bar (x) : f (star x) = (f x).adjugate
  smul (t : ZMod p) (x) : f (t • x)=t • f x

noncomputable def localModel (hp : p≠2) : Model p := Classical.choice <| by
  classical
  obtain ⟨a,b,hab,h2⟩ := exists_splitting p hp
  refine ⟨?_⟩
  exact ⟨RingEquiv.ofBijective (splitHom a b hab) (split_iso a b hab h2),split_det a b hab,
    split_trace a b hab,split_star a b hab,fun t x => by
      change matrixOf a b (t • x) = t • matrixOf a b x
      ext i j; fin_cases i <;> fin_cases j <;> simp [matrixOf] <;> ring⟩

variable (M : Model p)

def residue : Quaternion ℤ →+* M2 (ZMod p) := M.f.toRingHom.comp (red p)

lemma residue_zero (x : Quaternion ℤ) : residue M x = 0 ↔ red p x = 0 :=
  M.f.map_eq_zero_iff

lemma residue_star (x : Quaternion ℤ) : residue M (star x) = (residue M x).adjugate := by
  change M.f (red p (star x)) = _
  rw [red_star,M.bar]
  rfl

lemma residue_det (x : Quaternion ℤ) : (residue M x).det = (normSq x : ℤ) :=
  (M.det _).trans (red_norm p x).symm

lemma norm_prime_nonzero {x : Quaternion ℤ} (hx : normSq x = p) : residue M x ≠ 0 := by
  intro h
  obtain ⟨v,hv⟩ := (div_iff p x).mp ((residue_zero M x).mp h)
  have pp := Fact.out (p:=p.Prime)
  have hh := congrArg normSq hv
  rw [hx,norm_smul,pow_two,mul_assoc] at hh
  have eq := mul_left_cancel₀ (by exact_mod_cast pp.ne_zero : (p:ℤ)≠0)
    (show (p:ℤ)*1=p*((p:ℤ)*normSq v) by simpa using hh)
  have hd : (p:ℤ) ∣ 1 := ⟨_,eq⟩
  have hdn : p ∣ 1 := by exact_mod_cast hd
  exact pp.not_dvd_one hdn

lemma exists_at_line (hp : p≠2) (l : Option (ZMod p)) :
    ∃ x : Quaternion ℤ, normSq x = p ∧ inLine l (residue M x) := by
  let S := {a : Quaternion (ZMod p) | inLine l (M.f a)}
  apply find_generator Fact.out hp S
  · intro a ha b; change inLine l (M.f (a*b)); rw [map_mul]; exact line_mul ha _
  · intro r a ha; change inLine l (M.f (r • a)); rw [M.smul]; exact line_smul ha _
  · intro a ha; rw [←M.det]; exact det_line ha
  · let B : M2 (ZMod p) := vecMulVec (direction l) ![1,0]
    refine ⟨M.f.symm B,?_,?_⟩
    · change inLine l (M.f (M.f.symm B))
      rw [M.f.apply_symm_apply]
      cases l <;> intro j <;> fin_cases j <;> simp [B,vecMulVec,direction]
    · intro h
      have := congrArg M.f h
      rw [M.f.apply_symm_apply,map_zero] at this
      cases l with
      | none => simpa [B,vecMulVec,direction] using congrArg (fun m:M2 (ZMod p) => m 1 0) this
      | some r => simpa [B,vecMulVec,direction] using congrArg (fun m:M2 (ZMod p) => m 0 0) this

lemma scalar_cancel (d : ℤ) (hd : d≠0) {x y : Quaternion ℤ} (h : d • x = d • y) : x=y := by
  apply QuaternionAlgebra.ext
  all_goals
    first
    | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ => x.re) h)
    | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ => x.imI) h)
    | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ => x.imJ) h)
    | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ => x.imK) h)

lemma divide_left {q w : Quaternion ℤ} (hq : normSq q=p) {l : Option (ZMod p)}
    (hl : inLine l (residue M q)) (hw : inLine l (residue M w)) :
    ∃ x, w=q*x := by
  have hz := (adj_mul_zero_iff (norm_prime_nonzero M hq) hl (residue M w)).mpr hw
  rw [←residue_star,←map_mul,residue_zero] at hz
  obtain ⟨x,hx⟩ := (div_iff p _).mp hz
  refine ⟨x,?_⟩
  apply scalar_cancel (p:ℤ) (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have he := congrArg (q*·) hx
  simpa only [←mul_assoc,self_mul_star,hq,coe_mul_eq_smul,Algebra.mul_smul_comm] using he

lemma same_line_iff {q w : Quaternion ℤ} (hq : normSq q=p) (hw : normSq w=p)
    {l : Option (ZMod p)} (hl : inLine l (residue M q)) :
    inLine l (residue M w) ↔ ∃ u : Quaternion ℤ, normSq u=1 ∧ w=q*u := by
  constructor
  · intro hh
    obtain ⟨u,hu⟩ := divide_left M hq hl hh
    have h := hw
    rw [hu,map_mul,hq] at h
    refine ⟨u,?_,hu⟩
    apply mul_left_cancel₀ (by exact_mod_cast (Fact.out:p.Prime).ne_zero : (p:ℤ)≠0)
    simpa using h
  · rintro ⟨u,_,rfl⟩; rw [map_mul]; exact line_mul hl _

end TunnellQuaternion

end

section

/- Eight integral quaternions represent each projective line at an odd prime. -/

namespace TunnellQuaternion

open Finset Quaternion

variable {p : ℕ} [Fact p.Prime] (M : Model p)

lemma unique_class {q : QInt} (hq : normSq q=p) : ∃! l, inLine l (residue M q) := by
  apply line_unique _ (norm_prime_nonzero M hq)
  rw [residue_det,hq]
  simp

noncomputable def classOf (q : QInt) : Option (ZMod p) :=
  if h : normSq q = p then (unique_class M h).exists.choose else none

lemma class_eq_iff {q : QInt} (hq : normSq q=p) (l : Option (ZMod p)) :
    classOf M q=l ↔ inLine l (residue M q) := by
  rw [classOf,dif_pos hq]
  have h := (unique_class M hq).exists.choose_spec
  constructor
  · rintro rfl
    exact h
  · exact fun h' => (unique_class M hq).unique h h'

lemma quatShell_one_card : (quatShell 1).card = 8 := by decide

lemma fiber_class_card (hp : p≠2) (l : Option (ZMod p)) :
    ((quatShell p).filter (fun q => classOf M q = l)).card = 8 := by
  classical
  obtain ⟨q,hq,hl⟩ := exists_at_line M hp l
  rw [←quatShell_one_card]
  symm
  apply card_nbij (fun u => q*u)
  · intro u hu
    have hu' := mem_quatShell.mp hu
    have hqu : normSq (q*u)=p := by rw [map_mul,hq,hu']; simp
    refine mem_filter.mpr ⟨mem_quatShell.mpr hqu,(class_eq_iff M hqu l).mpr ?_⟩
    rw [map_mul]
    exact line_mul hl _
  · intro u hu v hv h
    apply scalar_cancel (p:ℤ) (by exact_mod_cast (Fact.out:p.Prime).ne_zero)
    have he := congrArg (star q * ·) h
    simpa only [←mul_assoc,star_mul_self,hq,coe_mul_eq_smul] using he
  · intro w hw
    obtain ⟨hn,he⟩ := mem_filter.mp hw
    have hn' := mem_quatShell.mp hn
    obtain ⟨u,hu,hw⟩ := (same_line_iff M hq hn' hl).mp ((class_eq_iff M hn' l).mp he)
    exact ⟨u,mem_quatShell.mpr hu,hw.symm⟩

lemma card_class_mem (hp : p≠2) (L : Finset (Option (ZMod p))) :
    ((quatShell p).filter (fun q => classOf M q ∈ L)).card = 8*L.card := by
  classical
  have h := Finset.sum_fiberwise_eq_sum_filter (quatShell p) L (classOf M) (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  simpa [fiber_class_card M hp,mul_comm] using h.symm

end TunnellQuaternion

end

section

/- The odd-prime recurrence for the number of representations by four squares. -/

namespace TunnellQuaternion

open Finset Quaternion
open scoped Classical

noncomputable section

lemma quat_left_cancel {q u v : QInt} (hq : normSq q≠0) (h : q*u=q*v) : u=v := by
  apply scalar_cancel (normSq q) hq
  have he := congrArg (star q * ·) h
  simpa only [←mul_assoc, star_mul_self,coe_mul_eq_smul] using he

lemma count_left_factors {α : Type*} [DecidableEq α] (D : Finset α) (q : α→QInt) {d : ℕ}
    (hd : d≠0) (hq : ∀ a ∈ D, normSq (q a)=d) (n : ℕ) :
    D.card*(quatShell n).card = ∑ w ∈ quatShell (d*n),
      (D.filter (fun a => ∃ u : QInt, w=q a*u)).card := by
  classical
  let S := D ×ˢ quatShell n
  let f (a : α × QInt) := q a.1 * a.2
  have h : (S:Set _).MapsTo f (quatShell (d*n)) := by
    rintro ⟨a,u⟩ h
    obtain ⟨ha,hu⟩ := mem_product.mp h
    exact mem_quatShell.mpr (by simp [f,hq a ha,mem_quatShell.mp hu])
  rw [←card_product,card_eq_sum_card_fiberwise h]
  apply sum_congr rfl
  intro w hw
  apply card_nbij Prod.fst
  · rintro ⟨a,u⟩ h
    obtain ⟨hu,hf⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_product.mp hu).1,u,hf.symm⟩
  · rintro ⟨a,u⟩ hu ⟨b,v⟩ hv he
    change a=b at he
    subst b
    obtain ⟨hau,hw'⟩ := mem_filter.mp hu
    have ha := (mem_product.mp hau).1
    exact Prod.ext rfl (quat_left_cancel (by rw [hq a ha]; exact_mod_cast hd) (hw'.trans (mem_filter.mp hv).2.symm))
  · intro a ha
    obtain ⟨ha',u,rfl⟩ := mem_filter.mp ha
    have hw' := mem_quatShell.mp hw
    rw [map_mul,hq a ha',Nat.cast_mul] at hw'
    have hu := mul_left_cancel₀ (by exact_mod_cast hd : (d:ℤ)≠0) hw'
    exact ⟨(a,u),mem_filter.mpr ⟨mem_product.mpr ⟨ha',mem_quatShell.mpr hu⟩,rfl⟩,rfl⟩

lemma quatShell_prime_card {p : ℕ} [Fact p.Prime] (hp : p≠2) : (quatShell p).card=8*(p+1) := by
  simpa using card_class_mem (localModel hp) hp univ

lemma odd_factors_card {p : ℕ} [Fact p.Prime] (hp : p≠2) (n : ℕ) (w : QInt)
    (hw : w∈quatShell (p*n)) :
    ((quatShell p).filter (fun q => ∃ u : QInt, w=q*u)).card =
      if red p w=0 then 8*(p+1) else 8 := by
  classical
  let M := localModel hp
  have hdet : (residue M w).det=0 := by
    rw [residue_det,mem_quatShell.mp hw]
    simp
  split_ifs with h
  · have hw0 := (residue_zero M w).mpr h
    have hall : ∀ q ∈ quatShell p, ∃ u : QInt, w=q*u := by
      intro q hq
      have hqn := mem_quatShell.mp hq
      apply divide_left M hqn ((class_eq_iff M hqn _).mp rfl)
      rw [hw0]
      cases classOf M q <;> simp [inLine]
    simpa [filter_eq_self.mpr hall] using quatShell_prime_card hp
  · obtain ⟨l,hl,hu⟩ := line_unique _ (fun he => h ((residue_zero M w).mp he)) hdet
    rw [←fiber_class_card M hp l]
    congr 1
    apply filter_congr
    intro q hq
    have hqn := mem_quatShell.mp hq
    constructor
    · rintro ⟨u,rfl⟩
      apply hu
      rw [map_mul]
      exact line_mul ((class_eq_iff M hqn _).mp rfl) _
    · intro hq'
      exact divide_left M hqn ((class_eq_iff M hqn l).mp hq') hl

lemma imprimitive_quat_card {p : ℕ} (hp : p≠0) (n : ℕ) :
    ((quatShell (p*n)).filter (fun w => red p w=0)).card =
      if p∣n then (quatShell (n/p)).card else 0 := by
  classical
  split_ifs with h
  · symm
    apply card_nbij (fun u => (p:ℤ) • u)
    · intro u hu
      apply mem_filter.mpr ⟨mem_quatShell.mpr ?_,by rw [red_smul]; simp⟩
      rw [norm_smul,mem_quatShell.mp hu,pow_two,mul_assoc,←Nat.cast_mul, Nat.mul_div_cancel' h]
      simp
    · intro u _ v _ huv
      exact scalar_cancel p (by exact_mod_cast hp) huv
    · intro w hw
      obtain ⟨hn,hred⟩ := mem_filter.mp hw
      obtain ⟨u,rfl⟩ := (div_iff p w).mp hred
      refine ⟨u, mem_quatShell.mpr ?_,rfl⟩
      have hh := mem_quatShell.mp hn
      rw [norm_smul,Nat.cast_mul,←Nat.mul_div_cancel' h] at hh
      simp only [Nat.cast_mul] at hh
      apply mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hp : (p:ℤ)≠0))
      simpa [pow_two,mul_assoc] using hh
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hn,hred⟩ := mem_filter.mp hw
    obtain ⟨u,rfl⟩ := (div_iff p w).mp hred
    have hh := mem_quatShell.mp hn
    rw [norm_smul,pow_two,mul_assoc,Nat.cast_mul] at hh
    have e := mul_left_cancel₀ (by exact_mod_cast hp : (p:ℤ)≠0) hh
    exact h (by exact_mod_cast (show (p:ℤ)∣(n:ℤ) from ⟨_, e.symm⟩))

theorem quatShell_odd_recurrence {p : ℕ} [Fact p.Prime] (hp : p≠2) (n : ℕ) :
    (p+1)*(quatShell n).card = (quatShell (p*n)).card +
      (if p∣n then p*(quatShell (n/p)).card else 0) := by
  classical
  have h := count_left_factors (quatShell p) id (Fact.out:p.Prime).ne_zero (fun q hq => mem_quatShell.mp hq) n
  change _ = ∑ w ∈ quatShell (p*n), ((quatShell p).filter (fun q => ∃ u : QInt, w=q*u)).card at h
  rw [sum_congr rfl (odd_factors_card hp n),quatShell_prime_card hp] at h
  have split (w : QInt) : (if red p w=0 then 8*(p+1) else 8) = 8 + (if red p w=0 then 8*p else 0) := by
    split_ifs <;> omega
  simp_rw [split] at h
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,imprimitive_quat_card (Fact.out:p.Prime).ne_zero] at h
  simp only [nsmul_eq_mul] at h
  split_ifs at h ⊢ <;> nlinarith

end
end TunnellQuaternion

end

namespace TunnellQuaternion

/-- Jacobi's shell count in precisely the subtype used by Davies' reduction. -/
theorem primeSquareShell_card {p : ℕ} (hp : p.Prime) (hodd : 2 < p) :
    Fintype.card ↥(quatShell (p ^ 2)) = 8 * (1 + p + p ^ 2) := by
  letI : Fact p.Prime := ⟨hp⟩
  have htwo : p ≠ 2 := by omega
  have h := quatShell_odd_recurrence htwo p
  rw [quatShell_prime_card htwo, if_pos (dvd_refl p), Nat.div_self hp.pos,
    quatShell_one_card, ← pow_two] at h
  rw [Fintype.card_coe]
  nlinarith

end TunnellQuaternion

end

/- Source module NormalizedMagyar. -/
section

namespace OMA.DaviesMagyar

open Finset

/-- The Euclidean torus distance to the `k`-torsion grid, in real lift coordinates. -/
noncomputable def gridDistance (k : ℕ) (θ : Fin 4 → ℝ) : ℝ :=
  sInf (Set.range fun z : Fin 4 → ℤ => Real.sqrt (∑ i, (θ i - (z i : ℝ)/k)^2))

theorem gridDistance_nonneg (k : ℕ) (θ : Fin 4 → ℝ) : 0 ≤ gridDistance k θ :=
  le_csInf (Set.range_nonempty _) (fun _ ⟨_,h⟩ => h ▸ Real.sqrt_nonneg _)

theorem gridDistance_of_common_grid {k q : ℕ} (hk : 0 < k) (hq : 0 < q) (hdiv : k ∣ q)
    {R : ℝ} {θ : Fin 4 → ℝ} (hfar : ∀ z : Fin 4 → ℤ, R^2 ≤ ∑ i, (θ i - (z i : ℝ)/q)^2) :
    R ≤ gridDistance k θ := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨z,rfl⟩
  obtain ⟨m,hm⟩ := hdiv
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hm' : (q : ℝ) = (k : ℝ)*m := by exact_mod_cast hm
  have same (i : Fin 4) : (((z i * (m : ℤ) : ℤ) : ℝ)/q) = (z i : ℝ)/k := by
    push_cast
    field_simp
    rw [hm']
    ring
  have H := hfar (fun i => z i*(m : ℤ))
  simp_rw [same] at H
  exact Real.le_sqrt_of_sq_le H

noncomputable def decay (p : ℕ) (r : ℝ) : ℝ := (1 + (p : ℝ)*r)^(-(3/2 : ℝ))

end OMA.DaviesMagyar

end

/- Source module MagyarShell. -/
section

namespace OMA.DaviesMagyar

open Finset
open scoped BigOperators

abbrev FourSquareShell (p : ℕ) := ↥(TunnellQuaternion.quatShell (p ^ 2))

def coordinates (z : Quaternion ℤ) : Fin 4 → ℤ := ![z.re, z.imI, z.imJ, z.imK]

noncomputable def shellAngle (p : ℕ) (θ : Fin 4 → ℝ) (z : FourSquareShell p) : ℝ :=
  2 * Real.pi * ∑ i, (coordinates z.val i : ℝ) * θ i

noncomputable def shellAverage (p : ℕ) (θ : Fin 4 → ℝ) : ℝ :=
  (1 / (Fintype.card (FourSquareShell p) : ℝ)) * ∑ z, Real.cos (shellAngle p θ z)

noncomputable def shellExponentialSum (p : ℕ) (θ : Fin 4 → ℝ) : ℂ :=
  ∑ z, Complex.exp (((shellAngle p θ z : ℝ) : ℂ) * Complex.I)

end OMA.DaviesMagyar

end

/- Source module MagyarMinorArcs. -/
section

namespace OMA.DaviesMagyar

open Finset Filter
open scoped Topology

def MinorArcConclusion (M : ℕ → (Fin 4 → ℝ) → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ (q : ℕ) (C : ℝ), 0 < q ∧ 0 < C ∧
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → 2 < p → ∀ θ : Fin 4 → ℝ,
      (∀ z : Fin 4 → ℤ, (C/p)^2 ≤ ∑ i, (θ i-(z i : ℝ)/q)^2) → |M p θ| ≤ e

end OMA.DaviesMagyar

end

/- Source module ActualMinorArc. -/
section

end

/- Source module MagyarAllRadii. -/
section

namespace OMA.DaviesMagyar

noncomputable def latticeSum (N : ℕ) (θ : Fin 4 → ℝ) : ℂ :=
  ∑ z : ↥(TunnellQuaternion.quatShell N), Complex.exp
    (((2 * Real.pi * ∑ i, (coordinates z.val i : ℝ) * θ i : ℝ) : ℂ) * Complex.I)

end OMA.DaviesMagyar

end

/- Source module ThetaShellBox. -/
section

namespace OMA.DaviesTheta

open Finset
open OMA.DaviesMagyar

/-- The integer coordinate interval used to enumerate the shell of squared norm `N`. -/
def box (N : ℕ) : Finset ℤ := Icc (-(N : ℤ)) (N : ℤ)

/-- Four signed coordinates in the box whose squared norm is exactly `N`. -/
noncomputable def shellBox (N : ℕ) : Finset (Fin 4 → ↥(box N)) :=
  univ.filter (fun x => ∑ i, (x i).val^2 = (N : ℤ))

private theorem coordinate_mem_box {N : ℕ} (z : ↥(TunnellQuaternion.quatShell N)) (i : Fin 4) :
    coordinates z.val i ∈ box N := by
  have h := z.property
  simp only [TunnellQuaternion.quatShell, mem_filter, mem_map_equiv, mem_product] at h
  obtain ⟨h0,h1,h2,h3⟩ := h.1
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem sq_coordinates (z : Quaternion ℤ) :
    ∑ i, (coordinates z i)^2 = Quaternion.normSq z := by
  rw [Quaternion.normSq_def']
  simp [Fin.sum_univ_succ, coordinates]
  ring

/-- Quaternion coordinates identify the registered shell with its bounded integer vectors. -/
noncomputable def shellBoxEquiv (N : ℕ) : ↥(TunnellQuaternion.quatShell N) ≃ ↥(shellBox N) where
  toFun z := ⟨fun i => ⟨coordinates z.val i, coordinate_mem_box z i⟩, by
    apply mem_filter.mpr
    exact ⟨mem_univ _, (sq_coordinates z.val).trans (TunnellQuaternion.mem_quatShell.mp z.property)⟩⟩
  invFun x := ⟨⟨(x.val 0).val, (x.val 1).val, (x.val 2).val, (x.val 3).val⟩, by
    apply TunnellQuaternion.mem_quatShell.mpr
    apply (TunnellQuaternion.normSq_mk _ _ _ _).trans
    have h := (mem_filter.mp x.property).2
    simpa [Fin.sum_univ_succ, add_assoc] using h⟩
  left_inv z := by rfl
  right_inv x := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    fin_cases i <;> rfl

/-- Reindexing the finite Fourier coefficient as the exact registered lattice sum. -/
theorem shellBox_sum_eq_latticeSum (N : ℕ) (θ : Fin 4 → ℝ) :
    (∑ x ∈ shellBox N, Complex.exp (((2*Real.pi*∑ i, ((x i).val : ℝ)*θ i : ℝ) : ℂ)*Complex.I)) =
      OMA.DaviesMagyar.latticeSum N θ := by
  let f (x : Fin 4 → ↥(box N)) := Complex.exp (((2*Real.pi*∑ i, ((x i).val : ℝ)*θ i : ℝ) : ℂ)*Complex.I)
  symm
  calc
    _ = ∑ z : ↥(TunnellQuaternion.quatShell N), f ((shellBoxEquiv N z).val) := rfl
    _ = ∑ x : ↥(shellBox N), f x.val := (shellBoxEquiv N).sum_comp (fun x => f x.val)
    _ = _ := Finset.sum_coe_sort (shellBox N) f

end OMA.DaviesTheta

end

/- Source module ShellCircleIntegral. -/
section

namespace OMA.DaviesTheta

open Finset AddCircle MeasureTheory

noncomputable def linearWeight (θ : ℝ) (k : ℤ) : ℂ :=
  Complex.exp (((2*Real.pi*((k : ℝ)*θ) : ℝ) : ℂ)*Complex.I)

/-- One truncated quadratic theta sum, with an arbitrary complex Gaussian parameter. -/
noncomputable def shellTheta (N : ℕ) (c : ℂ) (θ : ℝ) (α : UnitAddCircle) : ℂ :=
  thetaSum (fun k : ↥(box N) => k.val^2)
    (fun k => Complex.exp (c*(k.val : ℂ)^2)*linearWeight θ k.val) α

private theorem product_linearWeight (N : ℕ) (θ : Fin 4 → ℝ) (x : Fin 4 → ↥(box N)) :
    ∏ i, linearWeight (θ i) (x i).val =
      Complex.exp (((2*Real.pi*∑ i, ((x i).val : ℝ)*θ i : ℝ) : ℂ)*Complex.I) := by
  unfold linearWeight
  rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum]

private theorem product_gaussian {N : ℕ} (c : ℂ) {x : Fin 4 → ↥(box N)} (hx : x ∈ shellBox N) :
    ∏ i, Complex.exp (c*((x i).val : ℂ)^2) = Complex.exp (c*(N : ℂ)) := by
  have deg : ∑ i, (x i).val^2=(N : ℤ) := (mem_filter.mp hx).2
  have degC : ∑ i, ((x i).val : ℂ)^2=(N : ℂ) := by exact_mod_cast deg
  rw [← Complex.exp_sum, ← Finset.mul_sum, degC]

/-- Fourier extraction of the exact registered four-square shell at every radius.
Gaussian damping is constant on that shell. -/
theorem shellTheta_coefficient (N : ℕ) (c : ℂ) (θ : Fin 4 → ℝ) :
    fourierCoeff (fun α : UnitAddCircle => ∏ i, shellTheta N c (θ i) α) (N : ℤ) =
      Complex.exp (c*(N : ℂ))*OMA.DaviesMagyar.latticeSum N θ := by
  classical
  unfold shellTheta
  rw [theta_product_coefficient]
  rw [← shellBox_sum_eq_latticeSum, Finset.mul_sum]
  change ∑ x ∈ shellBox N, _ = _
  apply sum_congr rfl
  intro x hx
  rw [prod_mul_distrib, product_gaussian c hx, product_linearWeight]

end OMA.DaviesTheta

end

/- Source module GaussianSummability. -/
section

/-! Absolute summability of the damped integer theta series and its fourfold product. -/

namespace OMA.DaviesTheta

/-- The absolute weight of one integer Gaussian mode. -/
noncomputable def gaussianWeight (ρ : ℝ) (n : ℤ) : ℝ := Real.exp (-ρ*(n : ℝ)^2)

theorem gaussianWeight_nonneg (ρ : ℝ) (n : ℤ) : 0 ≤ gaussianWeight ρ n :=
  (Real.exp_pos _).le

theorem summable_gaussianWeight (ρ : ℝ) (hρ : 0 < ρ) : Summable (gaussianWeight ρ) := by
  have hs := summable_pow_mul_jacobiTheta₂_term_bound 0 (T := ρ/Real.pi) (div_pos hρ Real.pi_pos) 0
  apply hs.congr
  intro n
  simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero, gaussianWeight]
  congr 1
  field_simp <;> ring

private def fourTuple (I : Type*) : (Fin 4 → I) ≃ (((I × I) × I) × I) where
  toFun x := (((x 0,x 1),x 2),x 3)
  invFun z := ![z.1.1.1,z.1.1.2,z.1.2,z.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

theorem summable_gaussianProduct (ρ : ℝ) (hρ : 0 < ρ) :
    Summable (fun x : Fin 4 → ℤ => ∏ i, gaussianWeight ρ (x i)) := by
  let g := gaussianWeight ρ
  have h := summable_gaussianWeight ρ hρ
  have h₂ := h.mul_of_nonneg h (gaussianWeight_nonneg ρ) (gaussianWeight_nonneg ρ)
  have h₃ := h₂.mul_of_nonneg h (fun z => mul_nonneg (gaussianWeight_nonneg ρ _) (gaussianWeight_nonneg ρ _))
    (gaussianWeight_nonneg ρ)
  have h₄ := h₃.mul_of_nonneg h (fun z => mul_nonneg (mul_nonneg (gaussianWeight_nonneg ρ _)
    (gaussianWeight_nonneg ρ _)) (gaussianWeight_nonneg ρ _)) (gaussianWeight_nonneg ρ)
  exact (h₄.comp_injective (fourTuple ℤ).injective).congr
    (fun x => (Fin.prod_univ_four (fun i => g (x i))).symm)

theorem prod_tsum_four (w : Fin 4 → ℤ → ℂ) (hw : ∀ i, Summable (fun k => ‖w i k‖)) :
    (∏ i, (∑' k, w i k)) = ∑' x : Fin 4 → ℤ, ∏ i, w i (x i) := by
  let f₂ (z : ℤ × ℤ) := w 0 z.1 * w 1 z.2
  let f₃ (z : (ℤ × ℤ) × ℤ) := f₂ z.1 * w 2 z.2
  let f₄ (z : ((ℤ × ℤ) × ℤ) × ℤ) := f₃ z.1 * w 3 z.2
  have h₂ : Summable (fun z => ‖f₂ z‖) := (hw 0).mul_norm (hw 1)
  have h₃ : Summable (fun z => ‖f₃ z‖) := h₂.mul_norm (hw 2)
  have e₂ : (∑' n, w 0 n)*(∑' n, w 1 n) = ∑' z, f₂ z := tsum_mul_tsum_of_summable_norm (hw 0) (hw 1)
  have e₃ : (∑' z, f₂ z)*(∑' n, w 2 n) = ∑' z, f₃ z := tsum_mul_tsum_of_summable_norm h₂ (hw 2)
  have e₄ : (∑' z, f₃ z)*(∑' n, w 3 n) = ∑' z, f₄ z := tsum_mul_tsum_of_summable_norm h₃ (hw 3)
  rw [Fin.prod_univ_four,e₂,e₃,e₄,← (fourTuple ℤ).tsum_eq f₄]
  exact tsum_congr (fun x => (Fin.prod_univ_four (fun i => w i (x i))).symm)

end OMA.DaviesTheta

end

/- Source module InfiniteModes. -/
section

/-! Fourier extraction for an absolutely summable family of unit-circle modes. -/

namespace OMA.DaviesTheta

open AddCircle MeasureTheory

theorem fourierCoeff_tsum_modes {I : Type*} [Countable I] (k : I → ℤ) (w : I → ℂ)
    (hw : Summable (fun x => ‖w x‖)) (N : ℤ) :
    fourierCoeff (fun α : UnitAddCircle => ∑' x : I, w x*fourier (k x) α) N =
      ∑' x : I, if k x=N then w x else 0 := by
  let F (x : I) (α : UnitAddCircle) := fourier (-N) α*(w x*fourier (k x) α)
  have integ (x : I) : Integrable (F x) haarAddCircle :=
    ((fourier (-N)).continuous.mul (continuous_const.mul (fourier (k x)).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have norms (x : I) : ∫ α : UnitAddCircle, ‖F x α‖ ∂haarAddCircle = ‖w x‖ := by
    simp [F,norm_mul,fourier_apply,Circle.norm_coe]
  have int_norm : Summable (fun x : I => ∫ α : UnitAddCircle, ‖F x α‖ ∂haarAddCircle) := by
    simpa only [norms] using hw
  have each (x : I) : (∫ α : UnitAddCircle, F x α ∂haarAddCircle) = if k x=N then w x else 0 := by
    change fourierCoeff (fun α : UnitAddCircle => w x*fourier (k x) α) N = _
    rw [fourierCoeff.const_mul,fourierCoeff_fourier]
    by_cases h : k x=N <;> simp [h]
  unfold fourierCoeff
  simp only [smul_eq_mul, ← tsum_mul_left]
  change (∫ α : UnitAddCircle, ∑' x : I, F x α ∂haarAddCircle) = _
  rw [← integral_tsum_of_summable_integral_norm integ int_norm]
  simp only [each]

end OMA.DaviesTheta

end

/- Source module InfiniteShellSupport. -/
section

/-! The unrestricted lattice modes of any fixed energy have exactly the registered shell support. -/

namespace OMA.DaviesTheta

open Finset

def energy (x : Fin 4 → ℤ) : ℤ := ∑ i, (x i)^2

def unbox {N : ℕ} (v : Fin 4 → ↥(box N)) : Fin 4 → ℤ := fun i => (v i).val

private theorem unbox_injective (N : ℕ) : Function.Injective (@unbox N) := by
  intro x y eq
  funext i
  exact Subtype.ext (congrFun eq i)

private theorem shell_support (N : ℕ) (x : Fin 4 → ℤ) :
    energy x = (N : ℤ) ↔ x ∈ (shellBox N).image unbox := by
  classical
  constructor
  · intro hx
    let z : Quaternion ℤ := ⟨x 0,x 1,x 2,x 3⟩
    have hz : z ∈ TunnellQuaternion.quatShell N := by
      apply TunnellQuaternion.mem_quatShell.mpr
      rw [TunnellQuaternion.normSq_mk]
      simpa [energy,Fin.sum_univ_succ,add_assoc] using hx
    let v := shellBoxEquiv N ⟨z,hz⟩
    refine mem_image.mpr ⟨v.val,v.property,?_⟩
    funext i
    fin_cases i <;> rfl
  · rintro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2

theorem shell_tsum (N : ℕ) (a : (Fin 4 → ℤ) → ℂ) :
    (∑' x : Fin 4 → ℤ, if energy x=(N : ℤ) then a x else 0) = ∑ y ∈ shellBox N, a (unbox y) := by
  classical
  let S := (shellBox N).image unbox
  rw [tsum_eq_sum (s := S) (fun x hx => if_neg (fun he => hx ((shell_support N x).mp he)))]
  calc
    _ = ∑ x ∈ S, a x := sum_congr rfl (fun x hx => if_pos ((shell_support N x).mpr hx))
    _ = _ := sum_image (fun _ _ _ _ h => unbox_injective N h)

end OMA.DaviesTheta

end

/- Source module GaussianCircle. -/
section

/-! The full, untruncated Gaussian theta representation of the four-square shell. -/

namespace OMA.DaviesTheta

open Finset AddCircle MeasureTheory

noncomputable def gaussianAmplitude (ρ θ : ℝ) (k : ℤ) : ℂ :=
  (gaussianWeight ρ k : ℂ)*linearWeight θ k

noncomputable def gaussianTheta (ρ θ : ℝ) (α : UnitAddCircle) : ℂ :=
  ∑' k : ℤ, gaussianAmplitude ρ θ k * fourier (k^2) α

theorem gaussianAmplitude_norm (ρ θ : ℝ) (k : ℤ) :
    ‖gaussianAmplitude ρ θ k‖ = gaussianWeight ρ k := by
  simp [gaussianAmplitude,linearWeight,Complex.norm_exp,Complex.mul_re,gaussianWeight_nonneg]

theorem gaussianTheta_mode_norm (ρ θ : ℝ) (k : ℤ) (α : UnitAddCircle) :
    ‖gaussianAmplitude ρ θ k * fourier (k^2) α‖ = gaussianWeight ρ k := by
  rw [norm_mul,gaussianAmplitude_norm,fourier_apply,Circle.norm_coe,mul_one]

private theorem amplitude_as_exp (ρ θ : ℝ) (k : ℤ) : gaussianAmplitude ρ θ k =
    Complex.exp (-(ρ : ℂ)*(k : ℂ)^2)*linearWeight θ k := by
  simp [gaussianAmplitude,gaussianWeight,Complex.ofReal_exp]

/-- Four unrestricted, absolutely convergent one-dimensional Gaussian theta
series recover the exact shell sum at every nonnegative integer energy. -/
theorem gaussianTheta_shell_coefficient (N : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (θ : Fin 4 → ℝ) :
    fourierCoeff (fun α : UnitAddCircle => ∏ i, gaussianTheta ρ (θ i) α) (N : ℤ) =
      Complex.exp (-(ρ : ℂ)*(N : ℂ))*OMA.DaviesMagyar.latticeSum N θ := by
  classical
  let A (x : Fin 4 → ℤ) := ∏ i, gaussianAmplitude ρ (θ i) (x i)
  have hA : Summable (fun x : Fin 4 → ℤ => ‖A x‖) := by
    simpa only [A,norm_prod,gaussianAmplitude_norm] using summable_gaussianProduct ρ hρ
  have expand : (fun α : UnitAddCircle => ∏ i, gaussianTheta ρ (θ i) α) =
      fun α : UnitAddCircle => ∑' x : Fin 4 → ℤ, A x * fourier (energy x) α := by
    funext α
    unfold gaussianTheta
    rw [prod_tsum_four _ (fun i => by simpa only [gaussianTheta_mode_norm] using summable_gaussianWeight ρ hρ)]
    apply tsum_congr
    intro x
    rw [prod_mul_distrib]
    congr 1
    simp only [energy,Fin.prod_univ_four,Fin.sum_univ_four,fourier_add]
  rw [expand,fourierCoeff_tsum_modes _ _ hA,shell_tsum]
  rw [← shellTheta_coefficient N (-(ρ : ℂ)) θ]
  unfold shellTheta
  rw [theta_product_coefficient]
  change ∑ y ∈ shellBox N, A (unbox y) = ∑ y ∈ shellBox N, _
  apply sum_congr rfl
  intro y _
  simp only [A,unbox,amplitude_as_exp]

end OMA.DaviesTheta

end

/- Source module ShellPeriod. -/
section

namespace OMA.DaviesAssembly

open OMA.DaviesTheta OMA.DaviesMagyar AddCircle MeasureTheory Finset
open scoped Interval

noncomputable def shellIntegrand (p : ℕ) (θ : Fin 4 → ℝ) (x : ℝ) : ℂ :=
  fourier (-((p^2:ℕ):ℤ)) (x:UnitAddCircle) *
    ∏ i : Fin 4, gaussianTheta (1/(p:ℝ)^2) (θ i) (x:UnitAddCircle)

theorem gaussianTheta_continuous (ρ θ : ℝ) (hρ : 0<ρ) :
    Continuous (gaussianTheta ρ θ) :=
  continuous_tsum (fun k => continuous_const.mul (map_continuous (fourier (k^2))))
    (summable_gaussianWeight ρ hρ) (fun k x => (gaussianTheta_mode_norm ρ θ k x).le)

theorem shellIntegrand_continuous {p : ℕ} (hp : 0<p) (θ : Fin 4 → ℝ) :
    Continuous (shellIntegrand p θ) := by
  have hc := AddCircle.continuous_mk' (1:ℝ)
  apply ((map_continuous (fourier (-((p^2:ℕ):ℤ)))).comp hc).mul
  apply continuous_finsetProd
  intro i _
  exact (gaussianTheta_continuous _ _ (by positivity)).comp hc

theorem shellIntegrand_periodic (p : ℕ) (θ : Fin 4 → ℝ) :
    Function.Periodic (shellIntegrand p θ) 1 := by
  intro x
  simp only [shellIntegrand, AddCircle.coe_add_period]

theorem shellIntegrand_period_integral {p : ℕ} (hp : 0<p) (θ : Fin 4 → ℝ) :
    (∫ x in (0:ℝ)..1, shellIntegrand p θ x) =
      Complex.exp (-1) * latticeSum (p^2) θ := by
  have h := gaussianTheta_shell_coefficient (p^2) (1/(p:ℝ)^2) (by positivity) θ
  rw [fourierCoeff_eq_intervalIntegral _ _ 0] at h
  have hc : -(((1/(p:ℝ)^2:ℝ):ℂ))*((p^2:ℕ):ℂ) = -1 := by
    have hn : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    push_cast
    field_simp
  rw [hc] at h
  simpa only [shellIntegrand, zero_add, div_one, one_smul, smul_eq_mul] using h

end OMA.DaviesAssembly

end

/- Source module ResidueDecomposition. -/
section

/-! Splitting the full one-dimensional theta series at an arbitrary rational center. -/

namespace OMA.DaviesTheta

open Finset AddCircle

theorem tsum_residue_classes (q : ℕ) [NeZero q] (f : ℤ → ℂ) (hf : Summable f) :
    (∑' n : ℤ, f n) = ∑ r : Fin q, ∑' m : ℤ, f ((r.val : ℤ)+(q : ℤ)*m) := by
  let e : ℤ ≃ Fin q × ℤ := (Int.divModEquiv q).trans (Equiv.prodComm _ _)
  let g := fun p : Fin q × ℤ => f (e.symm p)
  have hg : Summable g := e.symm.summable_iff.mpr hf
  calc
    _ = ∑' p, g p := (e.symm.tsum_eq f).symm
    _ = _ := by
      rw [hg.tsum_prod,tsum_fintype]
      apply sum_congr rfl
      intro r _
      apply tsum_congr
      intro m
      change f (m*(q : ℤ)+(r.val : ℤ)) = _
      congr 1
      ring

noncomputable def complexWidth (ρ β : ℝ) : ℂ := (ρ : ℂ)/Real.pi - 2*(β : ℂ)*Complex.I

theorem complexWidth_re_pos {ρ : ℝ} (hρ : 0 < ρ) (β : ℝ) : 0 < (complexWidth ρ β).re := by
  simpa [complexWidth,←Complex.ofReal_div,Complex.mul_re] using div_pos hρ Real.pi_pos

noncomputable def archMode (t : ℂ) (θ : ℝ) (k : ℤ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ)*t*(k : ℂ)^2 + 2*Real.pi*Complex.I*(θ : ℂ)*(k : ℂ))

theorem rational_mode (q : ℕ) [NeZero q] (a k : ℤ) (ρ θ β : ℝ) :
    gaussianAmplitude ρ θ k*fourier (k^2) ((((a : ℝ)/q+β : ℝ)) : UnitAddCircle) =
      ZMod.stdAddChar ((a*k^2 : ℤ) : ZMod q) * archMode (complexWidth ρ β) θ k := by
  rw [gaussianAmplitude,gaussianWeight,linearWeight,Complex.ofReal_exp,
    fourier_coe_apply,ZMod.stdAddChar_coe,archMode,←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
  congr 1
  push_cast
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold complexWidth
  field_simp
  ring

/-- The quadratic rational phase is constant along every residue progression. -/
theorem gaussianTheta_residues (q : ℕ) [NeZero q] (a : ℤ) (ρ θ β : ℝ) (hρ : 0 < ρ) :
    gaussianTheta ρ θ ((((a : ℝ)/q+β : ℝ)) : UnitAddCircle) =
      ∑ r : Fin q, ZMod.stdAddChar ((a*(r.val : ℤ)^2 : ℤ) : ZMod q) *
        (∑' m : ℤ, archMode (complexWidth ρ β) θ ((r.val : ℤ)+(q : ℤ)*m)) := by
  let α : UnitAddCircle := (((a : ℝ)/q+β : ℝ) : UnitAddCircle)
  let f (k : ℤ) := gaussianAmplitude ρ θ k*fourier (k^2) α
  have hf : Summable f := Summable.of_norm (by simpa only [f,gaussianTheta_mode_norm] using summable_gaussianWeight ρ hρ)
  rw [gaussianTheta,tsum_residue_classes q f hf]
  apply sum_congr rfl
  intro r _
  rw [← tsum_mul_left]
  apply tsum_congr
  intro m
  dsimp only [f,α]
  rw [rational_mode]
  push_cast
  simp

end OMA.DaviesTheta

end

/- Source module ResiduePoisson. -/
section

/-! Poisson summation on one integer residue class, with a linear real frequency. -/

namespace OMA.DaviesTheta

open Complex

private theorem dual_exponent (P t q r θ k : ℂ) (hq : q ≠ 0) (ht : t ≠ 0) :
    (-P*t*r^2 + 2*P*I*θ*r) + (-P/(q^2*t)*(k+I*(I*q*θ-q*r*t))^2) =
      2*P*I*k*r/q + -P/t*(k/q-θ)^2 := by
  have shift : k+I*(I*q*θ-q*r*t) = k-q*θ-I*q*r*t := by
    rw [mul_sub]
    simp only [← mul_assoc, I_mul_I]
    ring
  rw [shift]
  field_simp
  ring_nf
  simp [I_sq] <;> ring

/-- The theta series on the progression `r+q*m` has a dual Gaussian centered
at `q*θ` and dual character `exp(2*π*I*k*r/q)`. -/
theorem residue_poisson (q : ℕ) (hq : 0 < q) (r : ℤ) (θ : ℝ) (t : ℂ) (ht : 0 < t.re) :
    (∑' m : ℤ, exp (-(Real.pi : ℂ)*t*((r : ℂ)+(q : ℂ)*(m : ℂ))^2
      + 2*(Real.pi : ℂ)*I*(θ : ℂ)*((r : ℂ)+(q : ℂ)*(m : ℂ)))) =
      1/((q : ℂ)^2*t)^(1/2 : ℂ) * ∑' k : ℤ,
        exp (2*(Real.pi : ℂ)*I*(k : ℂ)*(r : ℂ)/(q : ℂ)) *
        exp (-(Real.pi : ℂ)/t*((k : ℂ)/(q : ℂ)-(θ : ℂ))^2) := by
  let A := (q : ℂ)^2*t
  let B := I*(q : ℂ)*(θ : ℂ)-(q : ℂ)*(r : ℂ)*t
  let c := -(Real.pi : ℂ)*t*(r : ℂ)^2+2*(Real.pi : ℂ)*I*(θ : ℂ)*(r : ℂ)
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have ht' : t ≠ 0 := by rintro rfl; simpa using ht
  have hA : 0 < A.re := by
    have ar : A.re = (q : ℝ)^2*t.re := by simp [A, pow_two, mul_re, mul_im]
    rw [ar]
    positivity
  let F (m : ℤ) := exp (-(Real.pi : ℂ)*A*m^2+2*(Real.pi : ℂ)*B*m)
  let G (k : ℤ) := exp (-(Real.pi : ℂ)/A*(k+I*B)^2)
  have ps : (∑' m, F m) = 1/A^(1/2 : ℂ)*(∑' k, G k) := Complex.tsum_exp_neg_quadratic hA B
  calc
    _ = exp c*(∑' m, F m) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro m
      dsimp only [F]
      rw [← Complex.exp_add]
      congr 1
      dsimp [c,A,B]
      ring
    _ = (1/A^(1/2 : ℂ))*(exp c*(∑' k, G k)) := by rw [ps]; ring
    _ = _ := by
      congr 1
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      dsimp only [G]
      simp only [← Complex.exp_add]
      exact congrArg Complex.exp (dual_exponent _ _ _ _ _ _ hq' ht')

end OMA.DaviesTheta

end

/- Source module RationalPoisson. -/
section

/-! Exact Poisson expansion of the quadratic Gaussian theta series at a rational center. -/

namespace OMA.DaviesTheta

open Finset

noncomputable def dualWeight (q : ℕ) (t : ℂ) (θ : ℝ) (k : ℤ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ)/t*((k : ℂ)/(q : ℂ)-(θ : ℂ))^2)

noncomputable def gaussianPrefactor (q : ℕ) (t : ℂ) : ℂ := 1/((q : ℂ)^2*t)^(1/2 : ℂ)

theorem gaussianTheta_poisson_residues (q : ℕ) [NeZero q] (a : ℤ) (ρ θ β : ℝ) (hρ : 0 < ρ) :
    gaussianTheta ρ θ ((((a : ℝ)/q+β : ℝ)) : UnitAddCircle) =
      gaussianPrefactor q (complexWidth ρ β) * ∑ r : Fin q, ∑' k : ℤ,
        ZMod.stdAddChar ((a*(r.val : ℤ)^2 + k*r.val : ℤ) : ZMod q) * dualWeight q (complexWidth ρ β) θ k := by
  let t := complexWidth ρ β
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have ht : 0 < t.re := complexWidth_re_pos hρ β
  rw [gaussianTheta_residues q a ρ θ β hρ, mul_sum]
  apply sum_congr rfl
  intro r _
  have single := residue_poisson q hq (r.val : ℤ) θ t ht
  have dual_char (k : ℤ) : ZMod.stdAddChar ((k*(r.val : ℤ) : ℤ) : ZMod q) =
      Complex.exp (2*(Real.pi : ℂ)*Complex.I*(k : ℂ)*(r.val : ℂ)/(q : ℂ)) := by
    rw [ZMod.stdAddChar_coe]
    push_cast
    ring_nf
  have scaled : (∑' m : ℤ, archMode t θ ((r.val : ℤ)+(q : ℤ)*m)) =
      gaussianPrefactor q t * ∑' k : ℤ, ZMod.stdAddChar ((k*(r.val : ℤ) : ℤ) : ZMod q) * dualWeight q t θ k := by
    simp_rw [dual_char]
    simpa only [archMode,gaussianPrefactor,dualWeight,
      Int.cast_add,Int.cast_mul,Int.cast_natCast,mul_assoc] using single
  change _*(∑' m : ℤ, archMode t θ _) = gaussianPrefactor q t*_
  rw [scaled, mul_left_comm]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [Int.cast_add,AddChar.map_add_eq_mul,mul_assoc]

end OMA.DaviesTheta

end

/- Source module DualGaussian. -/
section

/-! Absolute summability of the translated dual Gaussian. -/

namespace OMA.DaviesTheta

open Complex

theorem dualWeight_norm (q : ℕ) (t : ℂ) (θ : ℝ) (k : ℤ) :
    ‖dualWeight q t θ k‖ = Real.exp (-(Real.pi*t⁻¹.re)*((k : ℝ)/(q : ℝ)-θ)^2) := by
  rw [dualWeight, Complex.norm_exp]
  congr 1
  have eq : ((k : ℂ)/(q : ℂ)-(θ : ℂ))^2 = ((((k : ℝ)/(q : ℝ)-θ)^2 : ℝ) : ℂ) := by push_cast; rfl
  have re_real (w : ℂ) (x : ℝ) : (w*(x : ℂ)).re = w.re*x := by
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [eq,re_real,div_eq_mul_inv,Complex.mul_re]
  simp only [Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
  ring

theorem dualWeight_summable_norm (q : ℕ) [NeZero q] (t : ℂ) (ht : 0 < t.re) (θ : ℝ) :
    Summable (fun k : ℤ => ‖dualWeight q t θ k‖) := by
  let δ := Real.pi*t⁻¹.re
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  have hδ : 0 < δ := mul_pos Real.pi_pos (by rw [Complex.inv_re]; exact div_pos ht (Complex.normSq_pos.mpr ht0))
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  let rate := δ/(2*(q : ℝ)^2)
  have hRate : 0 < rate := by dsimp [rate]; positivity
  have major (k : ℤ) : ‖dualWeight q t θ k‖ ≤ Real.exp (δ*θ^2)*gaussianWeight rate k := by
    rw [dualWeight_norm,gaussianWeight,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change -δ*((k : ℝ)/q-θ)^2 ≤ δ*θ^2 + -rate*(k : ℝ)^2
    have norm : rate*(k : ℝ)^2 = (δ/2)*((k : ℝ)/q)^2 := by dsimp [rate]; field_simp
    rw [neg_mul rate, norm]
    nlinarith [mul_nonneg hδ.le (sq_nonneg ((k : ℝ)/q-2*θ))]
  exact ((summable_gaussianWeight rate hRate).mul_left (Real.exp (δ*θ^2))).of_nonneg_of_le
    (fun k => norm_nonneg _) major

end OMA.DaviesTheta

end

/- Source module GaussPoisson. -/
section

/-! The rational-center theta transform in terms of the project's complete quadratic Gauss sum. -/

namespace OMA.DaviesTheta

open Finset OMA.DaviesGauss

private theorem finEquiv_cast {q : ℕ} [NeZero q] (r : Fin q) :
    ZMod.finEquiv q r = (r.val : ZMod q) := by
  cases q with
  | zero => exact Fin.elim0 r
  | succ n =>
    apply ZMod.val_injective
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt r.isLt]
    rfl

private theorem complete_fin (q : ℕ) [NeZero q] (a k : ℤ) :
    (∑ r : Fin q, ZMod.stdAddChar ((a*(r.val : ℤ)^2 + k*r.val : ℤ) : ZMod q)) =
      modComplete q a k := by
  calc
    _ = ∑ r : Fin q, ZMod.stdAddChar ((a : ZMod q)*(ZMod.finEquiv q r)^2+(k : ZMod q)*(ZMod.finEquiv q r)) := by
      apply sum_congr rfl
      intro r _
      simp [finEquiv_cast]
    _ = _ := Equiv.sum_comp (ZMod.finEquiv q).toEquiv
      (fun x : ZMod q => ZMod.stdAddChar ((a : ZMod q)*x^2+(k : ZMod q)*x))

theorem modComplete_norm_le (q : ℕ) [NeZero q] (a k : ZMod q) :
    ‖modComplete q a k‖ ≤ (q : ℝ) := by
  calc
    _ ≤ ∑ r : ZMod q, ‖ZMod.stdAddChar (a*r^2+k*r)‖ := norm_sum_le _ _
    _ = _ := by simp [ZMod.stdAddChar_apply,Circle.norm_coe,ZMod.card]

/-- For every rational center, the full theta transform is a sum over dual frequencies.
Its arithmetic factors are the existing complete Gauss sums for every modulus. -/
theorem gaussianTheta_eq_gauss_poisson (q : ℕ) [NeZero q] (a : ℤ) (ρ θ β : ℝ) (hρ : 0 < ρ) :
    gaussianTheta ρ θ ((((a : ℝ)/q+β : ℝ)) : UnitAddCircle) =
      gaussianPrefactor q (complexWidth ρ β) * ∑' k : ℤ,
        modComplete q (a : ZMod q) (k : ZMod q) * dualWeight q (complexWidth ρ β) θ k := by
  let t := complexWidth ρ β
  let χ (r : Fin q) (k : ℤ) := ZMod.stdAddChar ((a*(r.val : ℤ)^2+k*r.val : ℤ) : ZMod q)
  have hdual := dualWeight_summable_norm q t (complexWidth_re_pos hρ β) θ
  have hrow (r : Fin q) : Summable (fun k : ℤ => χ r k * dualWeight q t θ k) := by
    apply Summable.of_norm
    simpa only [χ,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul] using hdual
  rw [gaussianTheta_poisson_residues q a ρ θ β hρ]
  congr 1
  change (∑ r : Fin q, ∑' k : ℤ, χ r k*dualWeight q t θ k) = _
  rw [← Summable.tsum_finsetSum (s := univ) (fun r _ => hrow r)]
  apply tsum_congr
  intro k
  rw [← sum_mul]
  exact congrArg (· * dualWeight q t θ k) (complete_fin q a k)

end OMA.DaviesTheta

end

/- Source module FourThetaPoisson. -/
section

/-! Four-dimensional rational-center theta transform and its scalar prefactor. -/

namespace OMA.DaviesTheta

open Finset OMA.DaviesGauss

theorem four_gaussianTheta_eq_gauss_poisson (q : ℕ) [NeZero q] (a : ℤ) (ρ β : ℝ) (hρ : 0 < ρ)
    (θ : Fin 4 → ℝ) :
    (∏ i, gaussianTheta ρ (θ i) ((((a : ℝ)/q+β : ℝ)) : UnitAddCircle)) =
      gaussianPrefactor q (complexWidth ρ β)^4 * ∑' k : Fin 4 → ℤ,
        (∏ i, modComplete q (a : ZMod q) (k i : ZMod q))*(∏ i, dualWeight q (complexWidth ρ β) (θ i) (k i)) := by
  let t := complexWidth ρ β
  let f (i : Fin 4) (k : ℤ) := modComplete q a k*dualWeight q t (θ i) k
  have row (i : Fin 4) : Summable (fun k => ‖f i k‖) := by
    apply ((dualWeight_summable_norm q t (complexWidth_re_pos hρ β) (θ i)).mul_left (q : ℝ)).of_nonneg_of_le
      (fun k => norm_nonneg _)
    intro k
    change ‖modComplete q a k*dualWeight q t (θ i) k‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (modComplete_norm_le q _ _) (norm_nonneg _)
  simp_rw [gaussianTheta_eq_gauss_poisson q a ρ _ β hρ]
  rw [prod_mul_distrib]
  simp only [prod_const,card_univ,Fintype.card_fin]
  congr 1
  change (∏ i, ∑' k : ℤ, f i k) = _
  rw [prod_tsum_four f row]
  apply tsum_congr
  intro k
  exact prod_mul_distrib

end OMA.DaviesTheta

end

/- Source module UnitNumeratorPoisson. -/
section

/-! The rational-center theta transform summed over unit numerators, including inverse twists. -/

namespace OMA.DaviesTheta

open Finset OMA.DaviesGauss

/-- The arithmetic unit gives the center of four simultaneous one-dimensional transforms. -/
noncomputable def unitNumeratorTheta (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (ρ β : ℝ)
    (θ : Fin 4 → ℝ) : ℂ :=
  ∏ i, gaussianTheta ρ (θ i) ((((a : ZMod q).val : ℝ)/q+β : ℝ) : UnitAddCircle)

/-- Absolute summability on the unrestricted four-dimensional product lattice. -/
theorem summable_norm_four_product (w : Fin 4 → ℤ → ℂ) (hw : ∀ i, Summable (fun k => ‖w i k‖)) :
    Summable (fun k : Fin 4 → ℤ => ‖∏ i, w i (k i)‖) := by
  let pair (k : Fin 4 → ℤ) := (((k 0,k 1),k 2),k 3)
  have inj : Function.Injective pair := by
    intro x y h
    funext i
    fin_cases i
    · exact congrArg (fun z : ((ℤ × ℤ) × ℤ) × ℤ => z.1.1.1) h
    · exact congrArg (fun z : ((ℤ × ℤ) × ℤ) × ℤ => z.1.1.2) h
    · exact congrArg (fun z : ((ℤ × ℤ) × ℤ) × ℤ => z.1.2) h
    · exact congrArg (fun z : ((ℤ × ℤ) × ℤ) × ℤ => z.2) h
  have hp := (((hw 0).mul_norm (hw 1)).mul_norm (hw 2)).mul_norm (hw 3)
  exact (hp.comp_injective inj).congr (fun k => congrArg norm (Fin.prod_univ_four (fun i => w i (k i))).symm)

/-- Every fixed finite-modulus multiplier times the dual Gaussian series is absolutely summable. -/
theorem summable_norm_modular_dual (q : ℕ) [NeZero q] (A : (Fin 4 → ZMod q) → ℂ)
    (t : ℂ) (ht : 0 < t.re) (θ : Fin 4 → ℝ) :
    Summable (fun k : Fin 4 → ℤ => ‖A (fun i => (k i : ZMod q)) *
      (∏ i, dualWeight q t (θ i) (k i))‖) := by
  let B := ∑ s : Fin 4 → ZMod q, ‖A s‖
  have bounded (s : Fin 4 → ZMod q) : ‖A s‖ ≤ B :=
    single_le_sum (fun z _ => norm_nonneg (A z)) (mem_univ s)
  have h := summable_norm_four_product _ (fun i => dualWeight_summable_norm q t ht (θ i))
  apply (h.mul_left B).of_nonneg_of_le (fun k => norm_nonneg _)
  intro k
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (bounded _) (norm_nonneg _)

/-- For any finite subset and arbitrary complex weights, numerator summation takes
place entirely in the arithmetic factors. The dual Gaussian stays independent of the numerator. -/
theorem weighted_unit_numerator_poisson (q : ℕ) [NeZero q] (S : Finset (ZMod q)ˣ)
    (W : (ZMod q)ˣ → ℂ) (ρ β : ℝ) (hρ : 0 < ρ) (θ : Fin 4 → ℝ) :
    (∑ a ∈ S, W a*unitNumeratorTheta q a ρ β θ) =
      gaussianPrefactor q (complexWidth ρ β)^4 * ∑' k : Fin 4 → ℤ,
        (∑ a ∈ S, W a*∏ i, modComplete q a (k i : ZMod q)) *
          (∏ i, dualWeight q (complexWidth ρ β) (θ i) (k i)) := by
  let t := complexWidth ρ β
  let C (a : (ZMod q)ˣ) (k : Fin 4 → ℤ) := ∏ i, modComplete q a (k i : ZMod q)
  let D (k : Fin 4 → ℤ) := ∏ i, dualWeight q t (θ i) (k i)
  let P := gaussianPrefactor q t^4
  have row (a : (ZMod q)ˣ) : unitNumeratorTheta q a ρ β θ = P*(∑' k, C a k*D k) := by
    simpa only [unitNumeratorTheta,P,C,D,t,Int.cast_natCast,ZMod.natCast_zmod_val] using
      four_gaussianTheta_eq_gauss_poisson q (((a : ZMod q).val : ℕ) : ℤ) ρ β hρ θ
  have summ (a : (ZMod q)ˣ) : Summable (fun k => W a*(C a k*D k)) := by
    exact ((summable_norm_modular_dual q (fun y => ∏ i, modComplete q a (y i))
      t (complexWidth_re_pos hρ β) θ).of_norm).mul_left (W a)
  change _ = P*(∑' k, (∑ a ∈ S, W a*C a k)*D k)
  calc
    _ = ∑ a ∈ S, P*(∑' k, W a*(C a k*D k)) := by
      apply sum_congr rfl
      intro a _
      rw [row, tsum_mul_left]
      ring
    _ = P*(∑' k, ∑ a ∈ S, W a*(C a k*D k)) := by
      rw [← mul_sum,Summable.tsum_finsetSum (fun a _ => summ a)]
    _ = _ := by
      congr 1
      apply tsum_congr
      intro k
      rw [sum_mul]
      apply sum_congr rfl
      intro a _
      ring

end OMA.DaviesTheta

end

/- Source module IntervalNumeratorPoisson. -/
section

/-! The inverse-numerator interval multiplier appearing in the Farey partition of the shell integral. -/

namespace OMA.DaviesTheta

open Finset OMA.DaviesGauss OMA.DaviesCompletion

/-- The kernel extracting the squared radius factors at any unit rational center. -/
theorem fourier_at_unit_center (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (N : ℤ) (β : ℝ) :
    fourier (-N) ((((a : ZMod q).val : ℝ)/q+β : ℝ) : UnitAddCircle) =
      fourier (-N) ((β : ℝ) : UnitAddCircle) * ZMod.stdAddChar (-(a : ZMod q)*(N : ZMod q)) := by
  have rep : ((-((a : ZMod q).val : ℤ)*N : ℤ) : ZMod q) = -(a : ZMod q)*(N : ZMod q) := by simp
  rw [← rep,ZMod.stdAddChar_coe,fourier_coe_apply,fourier_coe_apply,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The interval weight on inverse numerators gives the exact incomplete multiplier. -/
theorem interval_unit_numerator_poisson (q : ℕ) [NeZero q] (start : ZMod q) (L : ℕ)
    (n : ZMod q) (ρ β : ℝ) (hρ : 0 < ρ) (θ : Fin 4 → ℝ) :
    (∑ a : (ZMod q)ˣ, intervalWeight start L ((a⁻¹ : (ZMod q)ˣ) : ZMod q)*
      (ZMod.stdAddChar (-(a : ZMod q)*n)*unitNumeratorTheta q a ρ β θ)) =
      gaussianPrefactor q (complexWidth ρ β)^4 * ∑' k : Fin 4 → ℤ,
        intervalMultiplier q start L n (fun i => (k i : ZMod q)) *
          (∏ i, dualWeight q (complexWidth ρ β) (θ i) (k i)) := by
  simpa only [intervalMultiplier,mul_assoc] using weighted_unit_numerator_poisson q univ
    (fun a => intervalWeight start L ((a⁻¹ : (ZMod q)ˣ) : ZMod q)*
      ZMod.stdAddChar (-(a : ZMod q)*n)) ρ β hρ θ

/-- The full shell Fourier integrand on unit rational centers, summed using an inverse interval. -/
theorem fourier_interval_unit_numerator_poisson (q : ℕ) [NeZero q] (start : ZMod q) (L : ℕ)
    (N : ℤ) (ρ β : ℝ) (hρ : 0 < ρ) (θ : Fin 4 → ℝ) :
    (∑ a : (ZMod q)ˣ, intervalWeight start L ((a⁻¹ : (ZMod q)ˣ) : ZMod q)*
      (fourier (-N) ((((a : ZMod q).val : ℝ)/q+β : ℝ) : UnitAddCircle)*unitNumeratorTheta q a ρ β θ)) =
      fourier (-N) ((β : ℝ) : UnitAddCircle) * (gaussianPrefactor q (complexWidth ρ β)^4 *
        ∑' k : Fin 4 → ℤ, intervalMultiplier q start L (N : ZMod q) (fun i => (k i : ZMod q)) *
          (∏ i, dualWeight q (complexWidth ρ β) (θ i) (k i))) := by
  rw [← interval_unit_numerator_poisson q start L (N : ZMod q) ρ β hρ θ,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [fourier_at_unit_center]
  ring

end OMA.DaviesTheta

end

/- Source module BetaEnvelope. -/
section

open MeasureTheory Filter
open scoped Topology

namespace OMA.DaviesBeta

/-- Whole-line envelope for the rescaled offset u = p² β. -/
noncomputable def betaEnvelope (a b c R u : ℝ) : ℝ :=
  (a + b*u^2)⁻¹ * Real.exp ((-c/(a+b*u^2))*R^2)

theorem betaEnvelope_nonneg {a b : ℝ} (ha : 0<a) (hb : 0<b) (c R u : ℝ) :
    0 ≤ betaEnvelope a b c R u := by unfold betaEnvelope; positivity

theorem betaEnvelope_continuous {a b : ℝ} (ha : 0<a) (hb : 0<b) (c R : ℝ) :
    Continuous (betaEnvelope a b c R) := by
  unfold betaEnvelope
  have h : ∀ u : ℝ, a+b*u^2≠0 := fun u => (by positivity : 0<a+b*u^2).ne'
  fun_prop (disch := assumption)

theorem betaEnvelope_major {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0≤c) (R u : ℝ) :
    ‖betaEnvelope a b c R u‖ ≤ (min a b)⁻¹ *(1+u^2)⁻¹ := by
  have hm := lt_min ha hb
  have den : (min a b)*(1+u^2) ≤ a+b*u^2 := by
    nlinarith [min_le_left a b, mul_le_mul_of_nonneg_right (min_le_right a b) (sq_nonneg u)]
  rw [Real.norm_of_nonneg (betaEnvelope_nonneg ha hb _ _ _)]
  calc
    betaEnvelope a b c R u ≤ (a+b*u^2)⁻¹ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (sq_nonneg _))
    _ = (a+b*u^2)⁻¹ := mul_one _
    _ ≤ ((min a b)*(1+u^2))⁻¹ := inv_anti₀ (by positivity) den
    _ = _ := by rw [mul_inv_rev, mul_comm]

theorem betaEnvelope_integrable {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0≤c) (R : ℝ) :
    Integrable (betaEnvelope a b c R) :=
  (integrable_inv_one_add_sq.const_mul ((min a b)⁻¹)).mono'
    (betaEnvelope_continuous ha hb c R).aestronglyMeasurable
    (ae_of_all _ (betaEnvelope_major ha hb hc R))

theorem betaEnvelope_integral_tendsto {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    Tendsto (fun R : ℝ => ∫ u : ℝ, betaEnvelope a b c R u) atTop (𝓝 0) := by
  have hlim (u : ℝ) : Tendsto (fun R => betaEnvelope a b c R u) atTop (𝓝 0) := by
    have hor : -c/(a+b*u^2) < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hc) (by positivity)
    have h := Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).const_mul_atTop_of_neg hor)
    simpa only [betaEnvelope, Function.comp_apply, mul_zero] using h.const_mul ((a+b*u^2)⁻¹)
  simpa only [integral_zero] using
    (tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (F := fun R : ℝ => betaEnvelope a b c R) (f := fun _ : ℝ => (0:ℝ))
      (fun u => (min a b)⁻¹*(1+u^2)⁻¹)
      (Eventually.of_forall fun R => (betaEnvelope_continuous ha hb c R).aestronglyMeasurable)
      (Eventually.of_forall fun R => ae_of_all _ (betaEnvelope_major ha hb hc.le R))
      (integrable_inv_one_add_sq.const_mul _) (ae_of_all _ hlim))

end OMA.DaviesBeta

end

/- Source module FareyGaussianParameter. -/
section

/-! The positive lower bound on the dual Gaussian decay inside a Farey arc. -/

namespace OMA.DaviesTheta

open Complex

noncomputable def complexGaussianTime (ρ β : ℝ) : ℂ := ((ρ/Real.pi : ℝ) : ℂ)-2*(β : ℂ)*I

noncomputable def dualGaussianParameter (ρ β q : ℝ) : ℝ :=
  Real.pi*((complexGaussianTime ρ β)⁻¹).re/q^2

/-- The real coefficient of the dual quadratic form after completing the square. -/
theorem dual_gaussian_parameter_eq (ρ β q : ℝ) (hρ : 0 < ρ) (hq : 0 < q) :
    dualGaussianParameter ρ β q =
      ρ/(q^2*((ρ/Real.pi)^2+4*β^2)) := by
  let t : ℂ := ((ρ/Real.pi : ℝ) : ℂ)-2*(β : ℂ)*I
  have tr : t.re = ρ/Real.pi := by simp [t,mul_re,mul_im]
  have ti : t.im = -2*β := by simp [t,mul_re,mul_im]
  have ns : normSq t = (ρ/Real.pi)^2+4*β^2 := by rw [normSq_apply,tr,ti]; ring
  change Real.pi*(t⁻¹).re/q^2 = _
  rw [inv_re,tr,ns]
  have hp := Real.pi_pos.ne'
  field_simp

/-- An absolute Gaussian floor from the two size inequalities defining the arc. -/
theorem dual_gaussian_parameter_lower {ρ β q : ℝ} (hρ : 0 < ρ) (hq : 0 < q)
    (hsize : q^2*ρ ≤ 1) (harc : q^2*β^2 ≤ ρ) :
    1/5 ≤ dualGaussianParameter ρ β q := by
  rw [dual_gaussian_parameter_eq ρ β q hρ hq]
  have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hb : ρ/Real.pi ≤ ρ := div_le_self hρ.le hπ
  have hs := (sq_le_sq₀ (div_pos hρ Real.pi_pos).le hρ.le).mpr hb
  have hden : 0 < q^2*((ρ/Real.pi)^2+4*β^2) := by positivity
  apply (le_div_iff₀ hden).mpr
  nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg q), mul_le_mul_of_nonneg_right hsize hρ.le]

/-- At Gaussian damping `1/N`, Farey's denominator and approximation bounds
make the dual parameter at least `1/5`, uniformly in the radius and denominator. -/
theorem farey_gaussian_parameter_lower {N q β : ℝ} (hN : 0 < N) (hq : 0 < q)
    (hsize : q^2 ≤ N) (harc : |β| ≤ 1/(q*Real.sqrt N)) :
    1/5 ≤ dualGaussianParameter (1/N) β q := by
  apply dual_gaussian_parameter_lower (one_div_pos.mpr hN) hq
  · rw [mul_one_div]
    exact (div_le_one hN).mpr hsize
  · have hi := (le_div_iff₀ (mul_pos hq (Real.sqrt_pos.mpr hN))).mp harc
    have hs := (sq_le_sq₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 1)).mpr hi
    rw [mul_pow,mul_pow,sq_abs,Real.sq_sqrt hN.le,one_pow] at hs
    exact (le_div_iff₀ hN).mpr (by linarith only [hs,show q^2*β^2*N = β^2*(q^2*N) by ring])

end OMA.DaviesTheta

end

/- Source module BetaPacket. -/
section

open MeasureTheory Filter
open scoped Topology

namespace OMA.DaviesBeta

/-- The localized Gaussian remaining after the four complete sums contribute q⁻⁴. -/
noncomputable def arcPacket (p d β : ℝ) : ℝ :=
  let ρ := 1/p^2
  let D := (ρ/Real.pi)^2+4*β^2
  D⁻¹ * Real.exp (-(ρ/2)*d^2/D)

noncomputable def arcMass (R : ℝ) : ℝ :=
  ∫ u : ℝ, betaEnvelope (Real.pi⁻¹^2) 4 (1/2) R u

theorem arcPacket_from_parameter {p q : ℝ} (hp : 0<p) (hq : 0<q) (d β : ℝ) :
    ((((1/p^2)/Real.pi)^2+4*β^2)⁻¹) *
      Real.exp (-(OMA.DaviesTheta.dualGaussianParameter (1/p^2) β q/2)*(q*d)^2) =
      arcPacket p d β := by
  rw [OMA.DaviesTheta.dual_gaussian_parameter_eq _ _ _ (by positivity) hq]
  unfold arcPacket
  congr 2
  field_simp

theorem arcPacket_rescale {p : ℝ} (hp : 0<p) (d β : ℝ) :
    arcPacket p d β = p^4 * betaEnvelope (Real.pi⁻¹^2) 4 (1/2) (p*d) (p^2*β) := by
  have hπ := Real.pi_pos.ne'
  have hp0 := hp.ne'
  have den : ((1/p^2)/Real.pi)^2+4*β^2 =
      ((Real.pi⁻¹)^2+4*(p^2*β)^2)/p^4 := by field_simp
  unfold arcPacket betaEnvelope
  dsimp only
  rw [den]
  have exp_eq : -(1/p^2/2)*d^2 / (((Real.pi⁻¹)^2+4*(p^2*β)^2)/p^4) =
      (-(1/2)/((Real.pi⁻¹)^2+4*(p^2*β)^2))*(p*d)^2 := by
    field_simp
  rw [exp_eq, inv_div]
  ring

theorem arcPacket_integrable {p : ℝ} (hp : 0<p) (d : ℝ) : Integrable (arcPacket p d) := by
  simp_rw [funext (arcPacket_rescale hp d)]
  exact ((betaEnvelope_integrable (by positivity : 0<Real.pi⁻¹^2) (by norm_num : (0:ℝ)<4)
    (by norm_num : (0:ℝ)≤1/2) (p*d)).comp_mul_left' (pow_ne_zero 2 hp.ne')).const_mul _

theorem arcPacket_total {p : ℝ} (hp : 0<p) (d : ℝ) :
    (∫ β : ℝ, arcPacket p d β)/p^2 = arcMass (p*d) := by
  simp_rw [arcPacket_rescale hp]
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (by positivity),
    smul_eq_mul, arcMass]
  field_simp

theorem arcPacket_set_le {p : ℝ} (hp : 0<p) (d : ℝ) (s : Set ℝ) :
    (∫ β in s, arcPacket p d β)/p^2 ≤ arcMass (p*d) := by
  rw [← arcPacket_total hp d]
  apply div_le_div_of_nonneg_right _ (sq_nonneg p)
  apply setIntegral_le_integral (arcPacket_integrable hp d)
  exact ae_of_all _ fun β => by unfold arcPacket; positivity

theorem arcMass_tendsto : Tendsto arcMass atTop (𝓝 0) :=
  betaEnvelope_integral_tendsto (by positivity) (by norm_num) (by norm_num)

end OMA.DaviesBeta

end

/- Source module BetaMassMeasurable. -/
section

/-! Measurability of the absolute four-square dual Gaussian as its offset varies. -/

open MeasureTheory

namespace OMA.DaviesBeta

open OMA.DaviesTheta

/-- Absolute dual Gaussian mass at offset β, with q⁻⁴ allocated to the arithmetic multiplier. -/
noncomputable def poissonMass (p : ℝ) (q : ℕ) (θ : Fin 4 → ℝ) (β : ℝ) : ℝ :=
  (‖complexWidth (1/p^2) β‖^2)⁻¹ *
  ∑' k : Fin 4 → ℤ, ‖∏ i, dualWeight q (complexWidth (1/p^2) β) (θ i) (k i)‖

end OMA.DaviesBeta

end

/- Source module GaussianPrefactor. -/
section

/-! The scalar factor in the four-dimensional Gaussian transform. -/

namespace OMA.DaviesTheta

theorem gaussianPrefactor_four (q : ℕ) (t : ℂ) :
    gaussianPrefactor q t ^ 4 = (((q : ℂ)^2*t)^2)⁻¹ := by
  let z := (q : ℂ)^2*t
  have half : (z^(1/2 : ℂ))^2=z := by
    rw [one_div]
    exact Complex.cpow_nat_inv_pow z (by decide : (2 : ℕ) ≠ 0)
  change (1 / z^(1/2 : ℂ))^4 = _
  rw [one_div, inv_pow, show (4 : ℕ) = 2*2 by decide, pow_mul,half]

theorem gaussianPrefactor_four_norm (q : ℕ) (t : ℂ) :
    ‖gaussianPrefactor q t ^ 4‖ = ((q : ℝ)^4*‖t‖^2)⁻¹ := by
  rw [gaussianPrefactor_four,norm_inv,norm_pow,norm_mul,norm_pow,Complex.norm_natCast,mul_pow,←pow_mul]

end OMA.DaviesTheta

end

/- Source module GaussianLocalization. -/
section

/-! Uniform Gaussian lattice bounds retaining exponential decay in the distance to a rational grid. -/

namespace OMA.DaviesTheta

open Finset OMA.DaviesMagyar

private noncomputable def squareDistance (w : Fin 4 → ℝ) (k : Fin 4 → ℤ) : ℝ :=
  ∑ i, ((k i : ℝ)-w i)^2

private theorem centered_summable (a : ℝ) (ha : 0 < a) :
    Summable (fun k : Fin 4 → ℤ => Real.exp (-a*∑ i, (k i : ℝ)^2)) := by
  apply (summable_gaussianProduct a ha).congr
  intro k
  change (∏ i, Real.exp (-a*(k i : ℝ)^2)) = _
  rw [Finset.mul_sum,Real.exp_sum]

/-- For fixed positive decay, the translated four-dimensional Gaussian has
uniformly bounded mass. Translation by the nearest lattice vector puts each
coordinate within a half of zero. -/
theorem uniform_gaussian_mass (a : ℝ) (ha : 0 < a) :
    ∃ C > (0 : ℝ), ∀ w : Fin 4 → ℝ,
      Summable (fun k : Fin 4 → ℤ => Real.exp (-a*∑ i, ((k i : ℝ)-w i)^2)) ∧
      (∑' k : Fin 4 → ℤ, Real.exp (-a*∑ i, ((k i : ℝ)-w i)^2)) ≤ C := by
  let g (k : Fin 4 → ℤ) := Real.exp (-(a/2)*∑ i, (k i : ℝ)^2)
  have hg : Summable g := centered_summable (a/2) (by positivity)
  have hsum : 0 ≤ ∑' k, g k := tsum_nonneg fun k => (Real.exp_pos _).le
  refine ⟨Real.exp (4*a)*(∑' k, g k)+1,by positivity,fun w => ?_⟩
  let R (i : Fin 4) := round (w i)
  let E : (Fin 4 → ℤ) ≃ (Fin 4 → ℤ) :=
    { toFun := fun k => k-R
      invFun := fun k => k+R
      left_inv := by intro k; simp
      right_inv := by intro k; simp }
  let F (k : Fin 4 → ℤ) := Real.exp (-a*squareDistance w k)
  have bnd (k : Fin 4 → ℤ) : F k ≤ Real.exp (4*a)*g (E k) := by
    have one (i : Fin 4) : ((E k i : ℤ) : ℝ)^2/2 ≤ ((k i : ℝ)-w i)^2+1 := by
      change (((k i-R i : ℤ) : ℝ)^2)/2 ≤ _
      rw [Int.cast_sub]
      have hsq : (w i - (R i : ℝ))^2 ≤ 1 := by
        have b : |w i - (R i : ℝ)| ≤ 1 := (abs_sub_round (w i)).trans (by norm_num)
        simpa using sq_le_sq' (abs_le.mp b).1 (abs_le.mp b).2
      nlinarith [sq_nonneg ((k i : ℝ)-2*w i+R i)]
    have s := Finset.sum_le_sum (s := univ) (fun i _ => one i)
    rw [← Finset.sum_div, sum_add_distrib] at s
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one] at s
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [F, g, squareDistance]
    nlinarith [mul_le_mul_of_nonneg_left s ha.le]
  have bound_sum : Summable fun k => Real.exp (4*a)*g (E k) := (hg.comp_injective E.injective).mul_left _
  have main_sum : Summable F := Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) bnd bound_sum
  refine ⟨main_sum,?_⟩
  calc
    _ ≤ ∑' k, Real.exp (4*a)*g (E k) := main_sum.tsum_le_tsum bnd bound_sum
    _ = Real.exp (4*a)*(∑' k, g k) := by rw [tsum_mul_left, E.tsum_eq]
    _ ≤ _ := by linarith

private theorem grid_lower (q : ℕ) (hq : 0 < q) (θ : Fin 4 → ℝ) (k : Fin 4 → ℤ) :
    ((q : ℝ)*gridDistance q θ)^2 ≤ squareDistance (fun i => q*θ i) k := by
  let U (z : Fin 4 → ℤ) := ∑ i, (θ i-(z i : ℝ)/q)^2
  have hn : 0 ≤ U k := sum_nonneg fun i _ => sq_nonneg _
  have lo : gridDistance q θ ≤ Real.sqrt (U k) :=
    csInf_le ⟨0,Set.forall_mem_range.mpr (fun z => Real.sqrt_nonneg _)⟩ (Set.mem_range_self k)
  have sq := (sq_le_sq₀ (gridDistance_nonneg _ _) (Real.sqrt_nonneg _)).mpr lo
  rw [Real.sq_sqrt hn] at sq
  have qn : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  calc
    _ = (q : ℝ)^2*(gridDistance q θ)^2 := mul_pow _ _ _
    _ ≤ (q : ℝ)^2*U k := mul_le_mul_of_nonneg_left sq (sq_nonneg _)
    _ = _ := by
      unfold U squareDistance
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      field_simp
      ring

/-- Exponential localization on the denominator-`q` grid. The constant
depends only on the fixed positive lower bound on the Gaussian parameter. -/
theorem gaussian_grid_localization (η₀ : ℝ) (hη₀ : 0 < η₀) :
    ∃ C > (0 : ℝ), ∀ (η : ℝ), η₀ ≤ η → ∀ (q : ℕ), 0 < q → ∀ θ : Fin 4 → ℝ,
      (∑' k : Fin 4 → ℤ, Real.exp (-η * ∑ i, ((k i : ℝ)-(q : ℝ)*θ i)^2)) ≤
        C * Real.exp (-(η/2)*((q : ℝ)*gridDistance q θ)^2) := by
  obtain ⟨C,hC,uniform⟩ := uniform_gaussian_mass (η₀/2) (by positivity)
  refine ⟨C,hC,fun η hη q hq θ => ?_⟩
  let w (i : Fin 4) := (q : ℝ)*θ i
  let D := squareDistance w
  let δ := (q : ℝ)*gridDistance q θ
  let A := Real.exp (-(η/2)*δ^2)
  let G (k : Fin 4 → ℤ) := Real.exp (-(η₀/2)*D k)
  let F (k : Fin 4 → ℤ) := Real.exp (-η*D k)
  obtain ⟨hg,hbound⟩ := uniform w
  have major (k : Fin 4 → ℤ) : F k ≤ A*G k := by
    have h₁ : δ^2 ≤ D k := grid_lower q hq θ k
    have h₂ : 0 ≤ D k := sum_nonneg fun i _ => sq_nonneg _
    have hp : 0 ≤ η := hη₀.le.trans hη
    dsimp only [F,A,G]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left h₁ hp, mul_le_mul_of_nonneg_right hη h₂]
  have hG : Summable G := hg
  have mg : Summable (fun k => A*G k) := hG.mul_left _
  have hF : Summable F := Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) major mg
  calc
    _ ≤ ∑' k, A*G k := hF.tsum_le_tsum major mg
    _ = A*(∑' k,G k) := tsum_mul_left
    _ ≤ A*C := mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = _ := mul_comm _ _

end OMA.DaviesTheta

end

/- Source module FourGaussianNorm. -/
section

/-! Norm and uniform localization of the actual fourfold dual Gaussian on Farey arcs. -/

namespace OMA.DaviesTheta

open Finset OMA.DaviesMagyar

theorem complexWidth_eq_time (ρ β : ℝ) : complexWidth ρ β = complexGaussianTime ρ β := by
  simp [complexWidth,complexGaussianTime]

theorem four_dualWeight_norm (q : ℕ) [NeZero q] (ρ β : ℝ) (θ : Fin 4 → ℝ) (k : Fin 4 → ℤ) :
    ‖∏ i, dualWeight q (complexWidth ρ β) (θ i) (k i)‖ =
      Real.exp (-dualGaussianParameter ρ β (q : ℝ)*∑ i, ((k i : ℝ)-(q : ℝ)*θ i)^2) := by
  rw [norm_prod]
  simp_rw [dualWeight_norm]
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [complexWidth_eq_time,dualGaussianParameter]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  field_simp

theorem complexWidth_norm_sq (ρ β : ℝ) :
    ‖complexWidth ρ β‖ ^ 2 = (ρ/Real.pi)^2+4*β^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,complexWidth_eq_time]
  simp [complexGaussianTime,Complex.mul_re,Complex.mul_im] <;> ring

end OMA.DaviesTheta

end

/- Source module BetaPoisson. -/
section

/-! Integration of the absolute four-dimensional dual Gaussian on every Farey arc. -/

open MeasureTheory Filter
open scoped Topology

namespace OMA.DaviesBeta

open OMA.DaviesTheta OMA.DaviesMagyar

theorem poissonMass_pointwise :
    ∃ K > (0:ℝ), ∀ (p : ℝ) (q : ℕ) [NeZero q] (θ : Fin 4 → ℝ) (β : ℝ),
      0<p → (q:ℝ)≤p → |β|≤1/((q:ℝ)*p) →
      poissonMass p q θ β ≤ K*arcPacket p (gridDistance q θ) β := by
  obtain ⟨K,hK,loc⟩ := gaussian_grid_localization (1/5) (by norm_num)
  refine ⟨K,hK,?_⟩
  intro p q inst θ β hp hqp harc
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hη := farey_gaussian_parameter_lower (N:=p^2) (q:=(q:ℝ)) (β:=β)
    (sq_pos_of_pos hp) hq ((sq_le_sq₀ hq.le hp.le).mpr hqp)
    (by simpa only [Real.sqrt_sq hp.le] using harc)
  have mass := loc _ hη q (NeZero.pos q) θ
  rw [poissonMass, complexWidth_norm_sq, ← arcPacket_from_parameter hp hq]
  simp_rw [four_dualWeight_norm]
  calc
    _ ≤ ((((1/p^2)/Real.pi)^2+4*β^2)⁻¹) * _ :=
      mul_le_mul_of_nonneg_left mass (by positivity)
    _ = _ := by ring

end OMA.DaviesBeta

end

/- Source module FareyNeighbors. -/
section

namespace OMA.DaviesFarey

variable {q : ℕ} [NeZero q]

def firstDen (P q : ℕ) : ℕ := P+1-q

/-- The representative of the residue in the length-q window ending at P. -/
def neighborDen (P : ℕ) (r : ZMod q) : ℕ :=
  firstDen P q + (r-(firstDen P q : ZMod q)).val

theorem neighborDen_window {P : ℕ} (hq : q ≤ P) (r : ZMod q) :
    P-q < neighborDen P r ∧ neighborDen P r ≤ P := by
  have hl := ZMod.val_lt (r-(firstDen P q : ZMod q))
  unfold neighborDen firstDen at *
  omega

omit [NeZero q] in
theorem neighborDen_unique {P d : ℕ} (hq : q ≤ P) (r : ZMod q)
    (lo : P-q < d) (hi : d ≤ P) (hd : (d : ZMod q) = r) :
    neighborDen P r = d := by
  have hd₁ : firstDen P q ≤ d := by unfold firstDen; omega
  have hd₂ : d-firstDen P q < q := by unfold firstDen; omega
  have e : r - (firstDen P q : ZMod q) = ((d - firstDen P q : ℕ) : ZMod q) := by
    rw [Nat.cast_sub hd₁, hd]
  rw [neighborDen, e, ZMod.val_natCast_of_lt hd₂]
  omega

def signedInverse (left : Bool) (a : (ZMod q)ˣ) : ZMod q :=
  if left then ↑(a⁻¹) else -↑(a⁻¹)

omit [NeZero q] in
theorem mul_signedInverse (left : Bool) (a : (ZMod q)ˣ) :
    (a : ZMod q) * signedInverse left a = if left then 1 else -1 := by
  have hi : (a : ZMod q) * (↑(a⁻¹) : ZMod q) = 1 := a.val_inv
  cases left <;> simp [signedInverse, hi]

theorem neighborDen_one {P : ℕ} (r : ZMod 1) : neighborDen P r = P := by
  have hval := ZMod.val_lt (r-(firstDen P 1 : ZMod 1))
  unfold neighborDen firstDen at *
  omega

def cutoffLength (P q K : ℕ) : ℕ := min q (K+1-firstDen P q)

theorem cutoffLength_le (P q K : ℕ) : cutoffLength P q K ≤ q := Nat.min_le_left _ _

theorem neighborDen_le_iff (P K : ℕ) (r : ZMod q) :
    neighborDen P r ≤ K ↔ (r-(firstDen P q : ZMod q)).val < cutoffLength P q K := by
  have hl := ZMod.val_lt (r-(firstDen P q : ZMod q))
  unfold neighborDen cutoffLength
  omega

theorem cyclic_lt_iff {L : ℕ} (hL : L ≤ q) (r a : ZMod q) :
    (r-a).val < L ↔ ∃ j : ℕ, j < L ∧ r=a+j := by
  constructor
  · intro hl
    refine ⟨(r-a).val, hl, ?_⟩
    rw [ZMod.natCast_zmod_val]
    abel
  · rintro ⟨j,hj,rfl⟩
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (hj.trans_le hL)]
    exact hj

theorem cutoff_interval (P K : ℕ) (r : ZMod q) :
    neighborDen P r ≤ K ↔ ∃ j : ℕ, j < cutoffLength P q K ∧ r=(firstDen P q : ZMod q)+j :=
  (neighborDen_le_iff P K r).trans (cyclic_lt_iff (cutoffLength_le P q K) _ _)

omit [NeZero q] in
/-- Reversing a consecutive set of L residues still gives a consecutive set. -/
theorem reflected_interval (a y : ZMod q) (L : ℕ) :
    (∃ j : ℕ, j < L ∧ -y=a+j) ↔
    (∃ k : ℕ, k < L ∧ y=(-a-((L-1:ℕ):ZMod q))+k) := by
  constructor
  · rintro ⟨j,hj,he⟩
    refine ⟨L-1-j, by omega, ?_⟩
    rw [Nat.cast_sub (by omega : j ≤ L-1)]
    linear_combination -he
  · rintro ⟨k,hk,he⟩
    refine ⟨L-1-k, by omega, ?_⟩
    rw [Nat.cast_sub (by omega : k ≤ L-1)]
    linear_combination -he

def inverseStart (left : Bool) (P q K : ℕ) : ZMod q :=
  if left then firstDen P q else -(firstDen P q : ZMod q) - ((cutoffLength P q K-1:ℕ):ZMod q)

theorem signed_cutoff_interval (left : Bool) (P K : ℕ) (a : (ZMod q)ˣ) :
    neighborDen P (signedInverse left a) ≤ K ↔
      ∃ j : ℕ, j < cutoffLength P q K ∧ (↑(a⁻¹):ZMod q) = inverseStart left P q K+j := by
  cases left
  · exact (cutoff_interval P K _).trans (reflected_interval _ _ _)
  · exact cutoff_interval P K _

noncomputable def offsetCutoff (q : ℕ) (β : ℝ) : ℕ := ⌊(1:ℝ)/(q*|β|)-q⌋₊

noncomputable def mediantRadius (q d : ℕ) : ℝ := 1/((q:ℝ)*(q+d))

theorem offset_le_mediant_iff {β : ℝ} (hβ : β ≠ 0) {d : ℕ} (hd : 0 < d) :
    |β| ≤ mediantRadius q d ↔ d ≤ offsetCutoff q β := by
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hb := abs_pos.mpr hβ
  rw [offsetCutoff, Nat.le_floor_iff' hd.ne', le_sub_iff_add_le, le_div_iff₀ (mul_pos hq hb),
    mediantRadius, le_div_iff₀ (mul_pos hq (add_pos hq hd'))]
  rw [show ((d:ℝ)+q)*(q*|β|) = |β| * (q*(q+d)) by ring]

noncomputable def strictCutoff (q : ℕ) (β : ℝ) : ℕ := ⌈(1:ℝ)/(q*|β|)-q⌉₊-1

theorem offset_lt_mediant_iff {β : ℝ} (hβ : β ≠ 0) {d : ℕ} (hd : 0 < d) :
    |β| < mediantRadius q d ↔ d ≤ strictCutoff q β := by
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hb := abs_pos.mpr hβ
  rw [strictCutoff, show ∀ c : ℕ, d ≤ c-1 ↔ d < c by intro c; omega,
    Nat.lt_ceil, lt_sub_iff_add_lt, lt_div_iff₀ (mul_pos hq hb),
    mediantRadius, lt_div_iff₀ (mul_pos hq (add_pos hq hd'))]
  rw [show ((d:ℝ)+q)*(q*|β|) = |β| * (q*(q+d)) by ring]

theorem weight_of_cutoff (left : Bool) (P K : ℕ) (a : (ZMod q)ˣ) :
    (if neighborDen P (signedInverse left a) ≤ K then (1:ℂ) else 0) =
      OMA.DaviesCompletion.intervalWeight (inverseStart left P q K) (cutoffLength P q K)
        (↑(a⁻¹):ZMod q) := by
  rw [OMA.DaviesCompletion.intervalWeight_eq_ite _ _ (cutoffLength_le P q K)]
  have iff := (signed_cutoff_interval left P K a).trans
    (cyclic_lt_iff (cutoffLength_le P q K) _ _).symm
  simp only [iff]

theorem mediantRadius_pos (d : ℕ) : 0 < mediantRadius q d := by
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  unfold mediantRadius
  positivity

noncomputable def cellParams (P q : ℕ) (β : ℝ) : ZMod q × ℕ :=
  if β < 0 then (inverseStart true P q (strictCutoff q β), cutoffLength P q (strictCutoff q β))
  else if β = 0 then (0,q)
  else (inverseStart false P q (offsetCutoff q β), cutoffLength P q (offsetCutoff q β))

/-- The exact half-open cell indicator at a fixed offset has one explicit common inverse-residue
interval for all unit numerators, with length at most the modulus. -/
theorem cellParams_spec {P : ℕ} (hq : q ≤ P) (β : ℝ) :
    (cellParams P q β).2 ≤ q ∧ ∀ a : (ZMod q)ˣ,
      (if -mediantRadius q (neighborDen P (signedInverse true a)) < β ∧
        β ≤ mediantRadius q (neighborDen P (signedInverse false a)) then (1:ℂ) else 0) =
          OMA.DaviesCompletion.intervalWeight (cellParams P q β).1 (cellParams P q β).2
            (↑(a⁻¹):ZMod q) := by
  rcases lt_trichotomy β 0 with neg | rfl | pos
  · let K := strictCutoff q β
    simp only [cellParams, if_pos neg]
    refine ⟨cutoffLength_le _ _ _,?_⟩
    intro a
    rw [← weight_of_cutoff]
    have hd := (Nat.zero_le _).trans_lt (neighborDen_window hq (signedInverse true a)).1
    have hr : β ≤ mediantRadius q (neighborDen P (signedInverse false a)) :=
      neg.le.trans (mediantRadius_pos _).le
    have hcrit : neighborDen P (signedInverse true a) ≤ K ↔
        -mediantRadius q (neighborDen P (signedInverse true a)) < β := by
      dsimp only [K]
      rw [← offset_lt_mediant_iff neg.ne hd, abs_of_neg neg]
      constructor <;> intro bound <;> linarith
    dsimp only [K] at hcrit
    simp only [hcrit, hr, and_true]
  · simp only [cellParams, lt_self_iff_false, if_false, if_true]
    refine ⟨le_rfl,?_⟩
    intro a
    rw [OMA.DaviesCompletion.intervalWeight_eq_ite _ _ le_rfl]
    simp only [neg_lt_zero, mediantRadius_pos, (mediantRadius_pos _).le, and_self, if_true,
      sub_zero, ZMod.val_lt]
  · let K := offsetCutoff q β
    simp only [cellParams, if_neg pos.not_gt, if_neg pos.ne']
    refine ⟨cutoffLength_le _ _ _,?_⟩
    intro a
    rw [← weight_of_cutoff]
    have hd := (Nat.zero_le _).trans_lt (neighborDen_window hq (signedInverse false a)).1
    have hl : -mediantRadius q (neighborDen P (signedInverse true a)) < β :=
      (neg_lt_zero.mpr (mediantRadius_pos _)).trans pos
    have hcrit : neighborDen P (signedInverse false a) ≤ K ↔
        β ≤ mediantRadius q (neighborDen P (signedInverse false a)) := by
      dsimp only [K]
      rw [← offset_le_mediant_iff pos.ne' hd, abs_of_pos pos]
    dsimp only [K] at hcrit
    simp only [hcrit, hl, true_and]

theorem neighbor_width_bounds {P : ℕ} (hq : q ≤ P) (r : ZMod q) :
    1/((q:ℝ)*(q+P)) ≤ mediantRadius q (neighborDen P r) ∧
      mediantRadius q (neighborDen P r) ≤ 1/((q:ℝ)*(P+1)) := by
  obtain ⟨hlo,hhi⟩ := neighborDen_window hq r
  have hq' : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hu : (neighborDen P r:ℝ) ≤ P := by exact_mod_cast hhi
  have hlow : ((P:ℝ)+1) ≤ q+neighborDen P r := by
    exact_mod_cast (show P+1 ≤ q+neighborDen P r by omega)
  unfold mediantRadius
  constructor <;> apply one_div_le_one_div_of_le (by positivity) <;> gcongr

end OMA.DaviesFarey

end

/- Source module FareyGroupedIntegral. -/
section

namespace OMA.DaviesFarey

open MeasureTheory Set Finset OMA.DaviesCompletion

variable {q P : ℕ} [NeZero q]

noncomputable def cellLeft (P : ℕ) (a : (ZMod q)ˣ) : ℝ :=
  -mediantRadius q (neighborDen P (signedInverse true a))

noncomputable def cellRight (P : ℕ) (a : (ZMod q)ˣ) : ℝ :=
  mediantRadius q (neighborDen P (signedInverse false a))

noncomputable def commonRadius (P q : ℕ) : ℝ := 1/((q:ℝ)*P)

noncomputable def cellWeight (P : ℕ) (β : ℝ) (a : (ZMod q)ˣ) : ℂ :=
  intervalWeight (cellParams P q β).1 (cellParams P q β).2 (↑(a⁻¹):ZMod q)

theorem cellWeight_mask (hq : q ≤ P) (β : ℝ) (a : (ZMod q)ˣ) :
    cellWeight P β a = if β ∈ Ioc (cellLeft P a) (cellRight P a) then 1 else 0 :=
  ((cellParams_spec hq β).2 a).symm

theorem cell_subset_common (hq : q ≤ P) (a : (ZMod q)ˣ) :
    Ioc (cellLeft P a) (cellRight P a) ⊆ Ioc (-commonRadius P q) (commonRadius P q) := by
  have h1 : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have h2 : (0:ℝ)<P := by exact_mod_cast (NeZero.pos q).trans_le hq
  have small (r : ZMod q) : mediantRadius q (neighborDen P r) ≤ commonRadius P q := by
    apply (neighbor_width_bounds hq r).2.trans
    unfold commonRadius
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
    linarith
  exact Ioc_subset_Ioc (neg_le_neg (small _)) (small _)

theorem commonRadius_pos (hq : q ≤ P) : 0 < commonRadius P q := by
  have h1 : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have h2 : (0:ℝ)<P := by exact_mod_cast (NeZero.pos q).trans_le hq
  unfold commonRadius
  positivity

private theorem cellWeight_mul_eq_indicator (hq : q ≤ P) (a : (ZMod q)ˣ) (f : ℝ → ℂ) :
    (fun β => cellWeight P β a * f β) = (Ioc (cellLeft P a) (cellRight P a)).indicator f := by
  funext β
  rw [cellWeight_mask hq]
  by_cases m : β ∈ Ioc (cellLeft P a) (cellRight P a) <;> simp [m]

theorem weighted_cell_integrable (hq : q ≤ P) (a : (ZMod q)ˣ) {f : ℝ → ℂ}
    (hf : Continuous f) :
    IntervalIntegrable (fun β => cellWeight P β a * f β) volume (-commonRadius P q)
      (commonRadius P q) := by
  rw [cellWeight_mul_eq_indicator hq]
  have hC := commonRadius_pos hq
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
  exact (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Ioc

/-- The exact common-offset version of the numerator sum for a fixed denominator.
The selector is the interval in the inverse residue and the integration window is 1/(qP). -/
theorem grouped_unit_cells (hq : q ≤ P) (f : (ZMod q)ˣ → ℝ → ℂ)
    (hf : ∀ a, Continuous (f a)) :
    (∑ a : (ZMod q)ˣ, ∫ β in (cellLeft P a)..(cellRight P a), f a β) =
      ∫ β in (-commonRadius P q)..(commonRadius P q), ∑ a : (ZMod q)ˣ,
        cellWeight P β a * f a β := by
  rw [intervalIntegral.integral_finsetSum (fun a _ => weighted_cell_integrable hq a (hf a))]
  apply Finset.sum_congr rfl
  intro a _
  rw [cellWeight_mul_eq_indicator hq]
  have hC := commonRadius_pos hq
  have hl : 0 < -cellLeft P a := by
    simp only [cellLeft, neg_neg]
    exact mediantRadius_pos _
  have hr : 0 < cellRight P a := mediantRadius_pos _
  rw [intervalIntegral.integral_of_le (by linarith : cellLeft P a ≤ cellRight P a),
    intervalIntegral.integral_of_le (by linarith : -commonRadius P q ≤ commonRadius P q),
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (cell_subset_common hq a)]

end OMA.DaviesFarey

end

/- Source module FareyRow. -/
section

/-! Pointwise Poisson domination and integration over one common denominator window. -/

namespace OMA.DaviesAssembly

open OMA.DaviesTheta OMA.DaviesBeta OMA.DaviesGauss OMA.DaviesFarey OMA.DaviesMagyar
open Finset MeasureTheory AddCircle Set
open scoped Interval

noncomputable def sourceRow (p q : ℕ) [NeZero q] (θ : Fin 4 → ℝ) (β : ℝ) : ℂ :=
  ∑ s : (ZMod q)ˣ, cellWeight p β s * shellIntegrand p θ (β + ((s : ZMod q).val:ℝ)/q)

theorem sourceRow_norm_le {p q : ℕ} [NeZero q] (hp : 0<p) (hqp : q≤p) (θ : Fin 4 → ℝ) (β : ℝ) :
    ‖sourceRow p q θ β‖ ≤ intervalPeak p q * poissonMass p q θ β := by
  let ρ := 1/(p:ℝ)^2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let a := (cellParams p q β).1
  let L := (cellParams p q β).2
  let D (k : Fin 4 → ℤ) := ∏ i : Fin 4, dualWeight q (complexWidth ρ β) (θ i) (k i)
  let M (k : Fin 4 → ℤ) := intervalMultiplier q a L ((p:ZMod q)^2) (fun i => (k i:ZMod q))
  have hd : Summable (fun k => ‖D k‖) := summable_norm_four_product _
    (fun i => dualWeight_summable_norm q _ (complexWidth_re_pos hρ β) (θ i))
  have hL : L≤q := (cellParams_spec hqp β).1
  have hsum : ‖∑' k : Fin 4 → ℤ, M k * D k‖ ≤
      (intervalPeak p q * (q:ℝ)^4) * ∑' k, ‖D k‖ := peak_series_bound p q a L hL D hd
  have eq : sourceRow p q θ β =
      fourier (-((p^2:ℕ):ℤ)) (β:UnitAddCircle) *
        (gaussianPrefactor q (complexWidth ρ β)^4 * ∑' k : Fin 4 → ℤ, M k*D k) := by
    have hcast : (((p^2:ℕ):ℤ):ZMod q) = (p:ZMod q)^2 := by norm_cast
    have four := fourier_interval_unit_numerator_poisson q a L ((p^2:ℕ):ℤ) ρ β hρ θ
    rw [hcast] at four
    simpa only [sourceRow, shellIntegrand, cellWeight, unitNumeratorTheta, ρ, M, D, a, L,
      add_comm β] using four
  rw [eq,norm_mul,norm_mul,fourier_apply,Circle.norm_coe,one_mul,gaussianPrefactor_four_norm]
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  calc
    _ ≤ ((q:ℝ)^4 * ‖complexWidth ρ β‖^2)⁻¹ *
        ((intervalPeak p q*(q:ℝ)^4) * ∑' k, ‖D k‖) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
      change _ = intervalPeak p q*((‖complexWidth ρ β‖^2)⁻¹ * ∑' k, ‖D k‖)
      rw [mul_inv_rev]
      field_simp

noncomputable def rowIntegral (p q : ℕ) [NeZero q] (θ : Fin 4 → ℝ) : ℂ :=
  ∫ β in (-commonRadius p q)..commonRadius p q, sourceRow p q θ β

theorem rowIntegral_bound : ∃ K > (0:ℝ), ∀ (p q : ℕ) [NeZero q], 0<p → q≤p →
    ∀ θ : Fin 4 → ℝ, ‖rowIntegral p q θ‖/(p:ℝ)^2 ≤
      K*intervalPeak p q*arcMass ((p:ℝ)*gridDistance q θ) := by
  obtain ⟨K,hK,major⟩ := poissonMass_pointwise
  refine ⟨K,hK,?_⟩
  intro p q _ hp hqp θ
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hqp' : (q:ℝ)≤p := by exact_mod_cast hqp
  let I := Set.Ioc (-commonRadius p q) (commonRadius p q)
  let d := gridDistance q θ
  have hr := commonRadius_pos hqp
  have integ := ((arcPacket_integrable hp' d).const_mul (K*intervalPeak p q)).restrict (s:=I)
  have estimate : ‖∫ β in I, sourceRow p q θ β‖ ≤ ∫ β in I, (K*intervalPeak p q)*arcPacket p d β := by
    apply norm_integral_le_of_norm_le integ
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet I)] with β hβ
    have hβ' : |β|≤1/((q:ℝ)*p) := abs_le.mpr ⟨hβ.1.le,hβ.2⟩
    exact (sourceRow_norm_le hp hqp θ β).trans
      ((mul_le_mul_of_nonneg_left (major p q θ β hp' hqp' hβ') (intervalPeak_nonneg p q)).trans_eq (by ring))
  rw [rowIntegral, intervalIntegral.integral_of_le (by linarith : -commonRadius p q ≤ commonRadius p q)]
  calc
    _ ≤ (∫ β in I, (K*intervalPeak p q)*arcPacket p d β)/(p:ℝ)^2 :=
      div_le_div_of_nonneg_right estimate (sq_nonneg _)
    _ = (K*intervalPeak p q)*((∫ β in I, arcPacket p d β)/(p:ℝ)^2) := by rw [integral_const_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (arcPacket_set_le hp' d I) (mul_nonneg hK.le (intervalPeak_nonneg p q))

end OMA.DaviesAssembly

end

/- Source module QualitativeShell. -/
section

/-! Qualitative head-and-tail estimates for the registered four-square shell. -/

namespace OMA.DaviesAssembly

open Finset Filter OMA.DaviesMagyar
open scoped Topology

/-- The coefficient recorded by the target is the real part of the complex shell sum,
divided by the cardinality of the entire signed shell. -/
theorem shellAverage_le_lattice_normalized {p : ℕ} (hp : p.Prime) (hodd : 2 < p)
    (θ : Fin 4 → ℝ) :
    |shellAverage p θ| ≤ ‖latticeSum (p^2) θ‖/(p:ℝ)^2 := by
  have posp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have card : (Fintype.card (FourSquareShell p):ℝ) = 8*(1+p+(p:ℝ)^2) := by
    exact_mod_cast TunnellQuaternion.primeSquareShell_card hp hodd
  have lecard : (p:ℝ)^2 ≤ (Fintype.card (FourSquareShell p):ℝ) := by
    rw [card]; nlinarith [sq_nonneg (p:ℝ)]
  have cosEq : (latticeSum (p^2) θ).re = ∑ z : FourSquareShell p, Real.cos (shellAngle p θ z) := by
    change (shellExponentialSum p θ).re = _
    simp only [shellExponentialSum, Complex.re_sum, Complex.exp_ofReal_mul_I_re]
  have habs : |(Fintype.card (FourSquareShell p):ℝ)| = (Fintype.card (FourSquareShell p):ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [shellAverage, ← cosEq, one_div_mul_eq_div, abs_div, habs]
  exact (div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (Nat.cast_nonneg _)).trans
    (div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos posp) lecard)

/-- The finite head can be dominated term by term, with its entire arithmetic cost included
in the sum of the weights. -/
theorem head_le_of_antitone (E : ℝ → ℝ) (anti : AntitoneOn E (Set.Ici 0))
    (S : Finset ℕ) (w radius : ℕ → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hw : ∀ q ∈ S, 0 ≤ w q) (far : ∀ q ∈ S, R ≤ radius q) :
    (∑ q ∈ S, w q * E (radius q)) ≤ (∑ q ∈ S, w q) * E R := by
  rw [Finset.sum_mul]
  exact sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
    (anti hR (hR.trans (far q hq)) (far q hq)) (hw q hq)

/-- A qualitative split into a finite rational-grid head with a decaying envelope
and an arbitrarily small denominator tail. -/
def ShellSplit (E : ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ Q : ℕ, 0 < Q ∧ ∃ A : ℝ, ∃ P : ℕ,
    ∀ p : ℕ, P ≤ p → p.Prime → 2 < p → ∀ R : ℝ, 0 < R → ∀ θ : Fin 4 → ℝ,
      (∀ k : ℕ, 0 < k → k ≤ Q → R ≤ (p:ℝ)*gridDistance k θ) →
      ‖latticeSum (p^2) θ‖/(p:ℝ)^2 ≤ A*E R + δ

/-- A single factorial grid contains every grid occurring in the finite head, so
the qualitative shell estimate implies the registered minor-arc statement. -/
theorem prime_minor_of_split (E : ℝ → ℝ) (hE : Tendsto E atTop (𝓝 0))
    (split : ShellSplit E) : OMA.DaviesDirectRotation.H1 := by
  change MinorArcConclusion shellAverage
  intro e he
  obtain ⟨Q,hQ,A,P,est⟩ := split (e/2) (by linarith)
  have small : Tendsto (fun R : ℝ => A*E R) atTop (𝓝 0) := by
    simpa using hE.const_mul A
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp (small.eventually_lt_const (show 0 < e/2 by linarith))
  let R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hmass : A*E R < e/2 := hR₀ R (le_max_left _ _)
  refine ⟨Q.factorial,R,Nat.factorial_pos _,hR,P,?_⟩
  intro p hpP hp hodd θ outside
  have posp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have far (k : ℕ) (hk : 0 < k) (hkQ : k ≤ Q) : R ≤ (p:ℝ)*gridDistance k θ := by
    have g := gridDistance_of_common_grid hk (Nat.factorial_pos _) (Nat.dvd_factorial hk hkQ) outside
    simpa only [mul_comm (gridDistance k θ)] using (div_le_iff₀ posp).mp g
  exact (shellAverage_le_lattice_normalized hp hodd θ).trans <|
    (est p hpP hp hodd R hR θ far).trans (by linarith)

end OMA.DaviesAssembly

end

/- Source module ArcMajorant. -/
section

/-! Reduction of the registered minor-arc estimate to the integrated localized
Farey-arc majorant for the actual four-square exponential sum. -/

namespace OMA.DaviesAssembly

open Finset MeasureTheory OMA.DaviesMagyar OMA.DaviesBeta

theorem arcMass_nonneg (R : ℝ) : 0 ≤ arcMass R :=
  integral_nonneg fun u => betaEnvelope_nonneg (by positivity) (by norm_num) _ _ u

theorem arcMass_antitoneOn : AntitoneOn arcMass (Set.Ici 0) := by
  intro R hR T hT hRT
  have hsq : R^2 ≤ T^2 := (sq_le_sq₀ hR hT).mpr hRT
  apply integral_mono (betaEnvelope_integrable (by positivity) (by norm_num) (by norm_num) T)
    (betaEnvelope_integrable (by positivity) (by norm_num) (by norm_num) R)
  intro u
  unfold betaEnvelope
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left hsq (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))

/-- The analytic estimate needed from the rational dissection of the Gaussian theta integral.
The denominator coefficient is independent of the dual lattice point and arc offset. -/
def ArcMajorant : Prop :=
  ∃ K > (0:ℝ), ∀ p : ℕ, p.Prime → 2 < p → ∀ θ : Fin 4 → ℝ,
    ‖latticeSum (p^2) θ‖/(p:ℝ)^2 ≤
      K * ∑ q ∈ Icc 1 p, intervalPeak p q * arcMass ((p:ℝ)*gridDistance q θ)

theorem shellSplit_of_modulus_majorant (bound : ArcMajorant) : ShellSplit arcMass := by
  obtain ⟨K,hK,bound⟩ := bound
  obtain ⟨B,hB,total⟩ := intervalPeak_total
  let M := arcMass 0+1
  have hM : 0<M := by dsimp [M]; linarith [arcMass_nonneg 0]
  intro δ hδ
  let τ := δ/(K*M)
  have hτ : 0<τ := div_pos hδ (mul_pos hK hM)
  obtain ⟨Q,hQ,tail⟩ := intervalPeak_tail τ hτ
  refine ⟨Q,hQ,K*B,Q,?_⟩
  intro p hpQ hp hodd R hR θ far
  let : Fact p.Prime := ⟨hp⟩
  have oddp := hp.odd_of_ne_two (by omega)
  let S := Icc 1 p
  let H := S.filter (fun q => q ≤ Q)
  let T := S.filter (fun q => ¬ q ≤ Q)
  let r (q : ℕ) := (p:ℝ)*gridDistance q θ
  let w := intervalPeak p
  let f (q : ℕ) := w q*arcMass (r q)
  have bounds {q : ℕ} (hq : q ∈ S) : 0 < q ∧ q ≤ p := mem_Icc.mp hq
  have headFar (q : ℕ) (hq : q ∈ H) : R ≤ r q := by
    obtain ⟨hs,hle⟩ := mem_filter.mp hq
    exact far q (bounds hs).1 hle
  have head : ∑ q ∈ H, f q ≤ B*arcMass R := by
    calc
      _ ≤ (∑ q ∈ H, w q)*arcMass R := head_le_of_antitone arcMass arcMass_antitoneOn
        H w r hR.le (fun q _ => intervalPeak_nonneg _ _) headFar
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (total p oddp H (fun _ hq => bounds (mem_filter.mp hq).1)) (arcMass_nonneg R)
  have tailWeight : ∑ q ∈ T, w q ≤ τ := by
    apply le_of_lt (tail p oddp hpQ T ?_)
    intro q hq
    obtain ⟨hs,hn⟩ := mem_filter.mp hq
    exact ⟨by omega, (bounds hs).2⟩
  have tailValue : ∑ q ∈ T, f q ≤ τ*M := by
    calc
      _ ≤ ∑ q ∈ T, w q*M := by
        apply sum_le_sum
        intro q _
        have hr : 0 ≤ r q := mul_nonneg (Nat.cast_nonneg _) (gridDistance_nonneg _ _)
        have small := arcMass_antitoneOn (Set.mem_Ici.mpr (le_refl (0:ℝ))) (Set.mem_Ici.mpr hr) hr
        exact mul_le_mul_of_nonneg_left (small.trans (by dsimp [M]; linarith)) (intervalPeak_nonneg _ _)
      _ = (∑ q ∈ T, w q)*M := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right tailWeight hM.le
  have split : (∑ q ∈ H, f q) + (∑ q ∈ T, f q) = ∑ q ∈ S, f q := sum_filter_add_sum_filter_not S _ _
  have major : ‖latticeSum (p^2) θ‖/(p:ℝ)^2 ≤ K*(∑ q ∈ S, f q) := bound p hp hodd θ
  rw [← split] at major
  calc
    _ ≤ K*(B*arcMass R+τ*M) := major.trans (mul_le_mul_of_nonneg_left (add_le_add head tailValue) hK.le)
    _ = _ := by dsimp [τ]; field_simp

theorem actual_minor_of_arc_majorant (bound : ArcMajorant) :
    OMA.DaviesDirectRotation.H1 :=
  prime_minor_of_split arcMass arcMass_tendsto (shellSplit_of_modulus_majorant bound)

end OMA.DaviesAssembly

end

/- Source module FiniteAssembly. -/
section

/-! Summing the denominator packets and removing the constant Gaussian shell damping. -/

namespace OMA.DaviesAssembly

open Finset MeasureTheory OMA.DaviesMagyar OMA.DaviesBeta

/-- Finite dissection and pointwise integral bounds required of the
denominator packets grouped by the rational center. -/
def CellIntegralBound : Prop :=
  ∃ K > (0:ℝ), ∀ p : ℕ, p.Prime → 2 < p → ∀ θ : Fin 4 → ℝ,
    ∃ I : ℕ → ℂ,
      (∫ x in (0:ℝ)..1, shellIntegrand p θ x) = ∑ q ∈ Icc 1 p, I q ∧
      ∀ q ∈ Icc 1 p, ‖I q‖/(p:ℝ)^2 ≤
        K * intervalPeak p q * arcMass ((p:ℝ)*gridDistance q θ)

theorem arc_majorant_of_cell_integrals (cells : CellIntegralBound) : ArcMajorant := by
  obtain ⟨K,hK,cells⟩ := cells
  refine ⟨Real.exp 1*K, mul_pos (Real.exp_pos _) hK,?_⟩
  intro p hp hodd θ
  obtain ⟨I,hI,est⟩ := cells p hp hodd θ
  have shell := (shellIntegrand_period_integral hp.pos θ).symm.trans hI
  have normShell := congrArg norm shell
  rw [norm_mul, Complex.norm_exp] at normShell
  simp only [Complex.neg_re, Complex.one_re] at normShell
  have cancel : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
  have remove : ‖latticeSum (p^2) θ‖ = Real.exp 1 * ‖∑ q ∈ Icc 1 p,I q‖ := by
    rw [← normShell, ← mul_assoc,cancel,one_mul]
  rw [remove,mul_div_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  calc
    ‖∑ q ∈ Icc 1 p,I q‖/(p:ℝ)^2 ≤ (∑ q ∈ Icc 1 p,‖I q‖)/(p:ℝ)^2 :=
      div_le_div_of_nonneg_right (norm_sum_le _ _) (sq_nonneg _)
    _ = ∑ q ∈ Icc 1 p, ‖I q‖/(p:ℝ)^2 := Finset.sum_div ..
    _ ≤ ∑ q ∈ Icc 1 p, K*intervalPeak p q*arcMass ((p:ℝ)*gridDistance q θ) :=
      sum_le_sum est
    _ = K*∑ q ∈ Icc 1 p, intervalPeak p q*arcMass ((p:ℝ)*gridDistance q θ) := by
      simp only [Finset.mul_sum, mul_assoc]

theorem actual_minor_of_cell_integrals (cells : CellIntegralBound) :
    OMA.DaviesDirectRotation.H1 :=
  actual_minor_of_arc_majorant (arc_majorant_of_cell_integrals cells)

end OMA.DaviesAssembly

end

/- Source module FareyAdjacency. -/
section

namespace OMA.DaviesFarey

noncomputable def frac (a : ℤ) (q : ℕ) : ℝ := (a:ℝ)/(q:ℝ)

theorem denominator_of_between {a b c : ℤ} {q r s : ℕ}
    (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (det : b*q-a*r=1)
    (left : frac a q < frac c s) (right : frac c s < frac b r) :
    q+r ≤ s := by
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  have left' : a*(s:ℤ)<c*(q:ℤ) := by
    exact_mod_cast (div_lt_div_iff₀ hq' hs').mp left
  have right' : c*(r:ℤ)<b*(s:ℤ) := by
    exact_mod_cast (div_lt_div_iff₀ hs' hr').mp right
  have l : 1 ≤ c*(q:ℤ)-a*s := by omega
  have u : 1 ≤ b*(s:ℤ)-c*r := by omega
  have L := mul_le_mul_of_nonneg_left l (show (0:ℤ) ≤ r by positivity)
  have U := mul_le_mul_of_nonneg_left u (show (0:ℤ) ≤ q by positivity)
  have eq : (q:ℤ)*(b*s-c*r)+(r:ℤ)*(c*q-a*s) = s := by
    linear_combination (s:ℤ)*det
  exact_mod_cast (show (q:ℤ)+(r:ℤ) ≤ s by linarith [U,L,eq])

theorem frac_gap {a b : ℤ} {q r : ℕ} (hq : 0<q) (hr : 0<r)
    (det : b*q-a*r=1) :
    frac b r - frac a q = 1 / ((q:ℝ)*r) := by
  have h : (b:ℝ)*q-a*r=1 := by exact_mod_cast det
  unfold frac
  field_simp
  linear_combination h

theorem mediant_offsets {a b : ℤ} {q r : ℕ} (hq : 0<q) (hr : 0<r)
    (det : b*q-a*r=1) :
    frac (a+b) (q+r) - frac a q = 1 / ((q:ℝ)*(q+r)) ∧
    frac b r - frac (a+b) (q+r) = 1 / ((r:ℝ)*(q+r)) := by
  have h₁ : (a+b)*(q:ℤ)-a*((q+r:ℕ):ℤ)=1 := by push_cast; linear_combination det
  have h₂ : b*((q+r:ℕ):ℤ)-(a+b)*r=1 := by push_cast; linear_combination det
  constructor
  · simpa only [Nat.cast_add] using frac_gap hq (by omega : 0<q+r) h₁
  · simpa only [Nat.cast_add,mul_comm (r:ℝ)] using frac_gap (by omega : 0<q+r) hr h₂

/-- A certified consecutive pair of Farey rationals of order P. Numerators may be signed. -/
structure FareyGap (P : ℕ) where
  a : ℤ
  q : ℕ
  b : ℤ
  r : ℕ
  hq : 0 < q
  hr : 0 < r
  q_le : q ≤ P
  r_le : r ≤ P
  det : b*q-a*r=1
  maximal : P < q+r

theorem FareyGap.no_between {P : ℕ} (g : FareyGap P) {c : ℤ} {s : ℕ}
    (hs : 0<s) (hP : s≤P) :
    ¬(frac g.a g.q < frac c s ∧ frac c s < frac g.b g.r) := by
  intro ⟨hl,hr⟩
  exact (Nat.not_lt_of_ge ((denominator_of_between g.hq g.hr hs g.det hl hr).trans hP)) g.maximal

theorem refine_to_gap (P : ℕ) (x : ℝ) (a b : ℤ) (q r : ℕ)
    (hq : 0<q) (hr : 0<r) (hqP : q≤P) (hrP : r≤P) (det : b*q-a*r=1)
    (xl : frac a q ≤ x) (xr : x ≤ frac b r) :
    ∃ g : FareyGap P, frac a q ≤ frac g.a g.q ∧
      frac g.a g.q ≤ x ∧ x ≤ frac g.b g.r ∧ frac g.b g.r ≤ frac b r := by
  by_cases last : P < q+r
  · exact ⟨⟨a,q,b,r,hq,hr,hqP,hrP,det,last⟩,le_rfl,xl,xr,le_rfl⟩
  · have hsum : q+r≤P := by omega
    have hm : 0<q+r := by omega
    obtain ⟨lower,upper⟩ := mediant_offsets hq hr det
    have hl : frac a q ≤ frac (a+b) (q+r) := by linarith [show 0 ≤ 1/((q:ℝ)*(q+r)) by positivity]
    have hu : frac (a+b) (q+r) ≤ frac b r := by linarith [show 0 ≤ 1/((r:ℝ)*(q+r)) by positivity]
    by_cases hit : x ≤ frac (a+b) (q+r)
    · have d : (a+b)*(q:ℤ)-a*((q+r:ℕ):ℤ)=1 := by push_cast; linear_combination det
      obtain ⟨g,ha,hx,hy,hb⟩ := refine_to_gap P x a (a+b) q (q+r) hq hm hqP hsum d xl hit
      exact ⟨g,ha,hx,hy,hb.trans hu⟩
    · have d : b*((q+r:ℕ):ℤ)-(a+b)*r=1 := by push_cast; linear_combination det
      obtain ⟨g,ha,hx,hy,hb⟩ := refine_to_gap P x (a+b) b (q+r) r hm hr hsum hrP d (le_of_not_ge hit) xr
      exact ⟨g,hl.trans ha,hx,hy,hb⟩
termination_by P+1-(q+r)
decreasing_by all_goals omega

theorem gaps_cover_unit {P : ℕ} (hP : 0<P) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ g : FareyGap P, 0 ≤ frac g.a g.q ∧ frac g.a g.q ≤ x ∧
      x ≤ frac g.b g.r ∧ frac g.b g.r ≤ 1 := by
  simpa [frac] using refine_to_gap P x 0 1 1 1 (by decide) (by decide) hP hP (by decide)
    (by simpa [frac] using hx.1) (by simpa [frac] using hx.2)

end OMA.DaviesFarey

end

/- Source module FareyPartition. -/
section

namespace OMA.DaviesFarey

open Finset MeasureTheory
open scoped Interval

/-- Fractions in the unit interval with a representative of denominator at most the order. -/
def fractions (P : ℕ) : Finset ℚ :=
  (Icc 1 P).biUnion fun q => (range (q+1)).image fun a : ℕ => (a:ℚ)/q

theorem mem_fractions_iff {P : ℕ} {x : ℚ} :
    x ∈ fractions P ↔ ∃ q : ℕ, 0 < q ∧ q ≤ P ∧ ∃ a : ℕ, a ≤ q ∧ (a:ℚ)/q=x := by
  simp only [fractions, mem_biUnion, mem_Icc, mem_image, mem_range, Nat.lt_succ_iff]
  grind

theorem fractions_bounds {P : ℕ} {x : ℚ} (hx : x ∈ fractions P) : 0 ≤ x ∧ x ≤ 1 := by
  obtain ⟨q,hq,_,a,ha,rfl⟩ := mem_fractions_iff.mp hx
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  exact ⟨by positivity, (div_le_iff₀ hq').mpr (by simpa using (show (a:ℚ) ≤ q by exact_mod_cast ha))⟩

/-- The sorted list is extended constantly beyond its last valid index. -/
structure Order (P : ℕ) where
  last : ℕ
  positive : 0 < last
  center : ℕ → ℚ
  first_eq : center 0 = 0
  last_eq : center last = 1
  strict : ∀ {i j}, i < j → j ≤ last → center i < center j
  bounded : ∀ i, center i ∈ fractions P
  exhaustive : ∀ x ∈ fractions P, ∃ i ≤ last, center i = x

noncomputable def order (P : ℕ) (hP : 0 < P) : Order P := by
  let s := fractions P
  have hz : (0:ℚ) ∈ s := mem_fractions_iff.mpr ⟨1, by decide, hP, 0, by decide, by norm_num⟩
  have hu : (1:ℚ) ∈ s := mem_fractions_iff.mpr ⟨1, by decide, hP, 1, by decide, by norm_num⟩
  have hn : 1 < s.card := Finset.one_lt_card.mpr ⟨0,hz,1,hu,by norm_num⟩
  let N := s.card-1
  have hcard : s.card=N+1 := by dsimp [N]; omega
  let e := s.orderEmbOfFin hcard
  let idx (i : ℕ) : Fin (N+1) := ⟨min i N, by omega⟩
  let f (i : ℕ) : ℚ := e (idx i)
  have all (x : ℚ) (h : x ∈ s) : ∃ i ≤ N, f i=x := by
    have h' : x ∈ Set.range e := by rw [show Set.range e = (s : Set ℚ) from s.range_orderEmbOfFin hcard]; exact h
    obtain ⟨j,hj⟩ := h'
    have hjN : j.val ≤ N := by have := j.isLt; omega
    refine ⟨j.val,hjN,?_⟩
    have eq : idx j.val = j := Fin.ext (min_eq_left hjN)
    exact (congrArg e eq).trans hj
  have mem (i : ℕ) : f i ∈ s := s.orderEmbOfFin_mem hcard _
  have mono : Monotone f := by
    intro i j hij
    exact e.monotone (show (idx i).val ≤ (idx j).val from min_le_min_right N hij)
  refine ⟨N,by dsimp [N]; omega,f,?_,?_,?_,mem,all⟩
  · obtain ⟨j,_,hj⟩ := all 0 hz
    exact le_antisymm ((mono (Nat.zero_le j)).trans hj.le) (fractions_bounds (mem _)).1
  · obtain ⟨j,hj,he⟩ := all 1 hu
    exact le_antisymm (fractions_bounds (mem _)).2 (he.ge.trans (mono hj))
  · intro i j hij hj
    apply e.strictMono
    change min i N < min j N
    simpa only [min_eq_left hj, min_eq_left (le_trans hij.le hj)] using hij

theorem Order.no_intermediate {P : ℕ} (o : Order P) {i : ℕ} (hi : i<o.last)
    {x : ℚ} (hx : x∈fractions P) : ¬(o.center i < x ∧ x < o.center (i+1)) := by
  obtain ⟨j,hj,rfl⟩ := o.exhaustive _ hx
  intro h
  rcases lt_trichotomy j i with hl|rfl|hr
  · exact (o.strict hl hi.le).not_gt h.1
  · exact h.1.false
  · rcases lt_or_eq_of_le (show i+1≤j by omega) with hl|rfl
    · exact (o.strict hl hj).not_gt h.2
    · exact h.2.false

/-- The mediant uses the reduced denominators of its endpoints. -/
noncomputable def mediant (x y : ℚ) : ℝ :=
  ((x:ℝ)*x.den+(y:ℝ)*y.den)/((x.den:ℝ)+y.den)

theorem mediant_formula (x y : ℚ) :
    mediant x y = ((x.num:ℝ)+y.num)/((x.den:ℝ)+y.den) := by
  have hx : (x.den:ℝ) ≠ 0 := by exact_mod_cast x.den_nz
  have hy : (y.den:ℝ) ≠ 0 := by exact_mod_cast y.den_nz
  simp [mediant, Rat.cast_def, hx, hy]

theorem mediant_between {x y : ℚ} (h : x<y) : (x:ℝ) < mediant x y ∧ mediant x y < (y:ℝ) := by
  have h' : (x:ℝ)<(y:ℝ) := by exact_mod_cast h
  have hx : (0:ℝ) < x.den := by exact_mod_cast x.den_pos
  have hy : (0:ℝ) < y.den := by exact_mod_cast y.den_pos
  rw [mediant, lt_div_iff₀ (add_pos hx hy), div_lt_iff₀ (add_pos hx hy)]
  constructor
  · nlinarith [mul_lt_mul_of_pos_right h' hy]
  · nlinarith [mul_lt_mul_of_pos_right h' hx]

noncomputable def Order.cut {P : ℕ} (o : Order P) (i : ℕ) : ℝ :=
  if i=0 then 0 else if i≤o.last then mediant (o.center (i-1)) (o.center i) else 1

@[simp] theorem Order.cut_zero {P : ℕ} (o : Order P) : o.cut 0=0 := by simp [Order.cut]

@[simp] theorem Order.cut_end {P : ℕ} (o : Order P) : o.cut (o.last+1)=1 := by simp [Order.cut]

theorem Order.cut_succ {P : ℕ} (o : Order P) {i : ℕ} (hi : i<o.last) :
    o.cut (i+1) = mediant (o.center i) (o.center (i+1)) := by simp [Order.cut,hi]

theorem Order.cut_mem {P : ℕ} (o : Order P) (i : ℕ) : o.cut i ∈ Set.Icc (0:ℝ) 1 := by
  cases i with
  | zero => simp
  | succ j =>
    by_cases h : j<o.last
    · have ht := mediant_between (o.strict (Nat.lt_succ_self j) h)
      rw [o.cut_succ h]
      have h1 := (fractions_bounds (o.bounded j)).1
      have h2 := (fractions_bounds (o.bounded (j+1))).2
      exact ⟨(show (0:ℝ)≤o.center j by exact_mod_cast h1).trans ht.1.le,
        ht.2.le.trans (by exact_mod_cast h2)⟩
    · simp [Order.cut, show ¬(j+1≤o.last) by omega]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact integration over the mediant cells, translated to offsets about each rational. -/
theorem Order.integral_eq_sum {P : ℕ} (o : Order P) {f : ℝ → E}
    (hf : IntervalIntegrable f volume 0 1) :
    (∫ x in (0:ℝ)..1, f x) =
    ∑ i ∈ range (o.last+1), ∫ β in (o.cut i-(o.center i:ℝ))..(o.cut (i+1)-(o.center i:ℝ)),
      f (β+(o.center i:ℝ)) := by
  simp only [intervalIntegral.integral_comp_add_right, sub_add_cancel]
  have hint (i : ℕ) (_ : i<o.last+1) : IntervalIntegrable f volume (o.cut i) (o.cut (i+1)) := by
    apply hf.mono_set
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)]
    exact Set.uIcc_subset_Icc (o.cut_mem _) (o.cut_mem _)
  simpa only [o.cut_zero, o.cut_end] using (intervalIntegral.sum_integral_adjacent_intervals hint).symm

end OMA.DaviesFarey

end

/- Source module FareyPartitionWidths. -/
section

namespace OMA.DaviesFarey

open Finset MeasureTheory

private def ratFrac (a : ℤ) (q : ℕ) : ℚ := (a:ℚ)/q

private theorem frac_as_rat (a : ℤ) (q : ℕ) : frac a q=(ratFrac a q:ℝ) := by
  simp [frac, ratFrac]

private theorem ratFrac_mem {P q : ℕ} {a : ℤ} (hq : 0<q) (hp : q≤P)
    (h0 : 0≤frac a q) (h1 : frac a q≤1) : ratFrac a q ∈ fractions P := by
  have p : (0:ℝ)<q := by exact_mod_cast hq
  have a0 : 0≤a := by
    exact_mod_cast (nonneg_of_mul_nonneg_left (show (0:ℝ)≤a*(q:ℝ)⁻¹ by simpa [frac,div_eq_mul_inv] using h0) (inv_pos.mpr p))
  have aq : a≤q := by
    exact_mod_cast (show (a:ℝ)≤q by simpa using (div_le_iff₀ p).mp h1)
  have ca : (a.toNat:ℤ)=a := Int.toNat_of_nonneg a0
  refine mem_fractions_iff.mpr ⟨q,hq,hp,a.toNat,by omega,?_⟩
  unfold ratFrac
  congr 1
  exact_mod_cast ca

private theorem rational_data {a : ℤ} {q : ℕ} (hq : 0<q)
    (h : IsCoprime a (q:ℤ)) :
    (ratFrac a q).num=a ∧ (ratFrac a q).den=q := by
  have hc := Int.isCoprime_iff_nat_coprime.mp h
  have hp : (0:ℤ)<q := by exact_mod_cast hq
  constructor
  · simpa [ratFrac] using Rat.num_div_eq_of_coprime hp hc
  · have e : ((ratFrac a q).den : ℤ) = q := by simpa [ratFrac] using Rat.den_div_eq_of_coprime hp hc
    exact_mod_cast e

theorem Order.consecutive_gap {P : ℕ} (o : Order P) {i : ℕ} (hi : i<o.last) :
    ∃ g : FareyGap P, g.a=(o.center i).num ∧ g.q=(o.center i).den ∧
      g.b=(o.center (i+1)).num ∧ g.r=(o.center (i+1)).den := by
  let l := o.center i
  let r := o.center (i+1)
  let x := ((l:ℝ)+(r:ℝ))/2
  have hp : 0<P := by
    obtain ⟨q,hq,hle,_⟩ := mem_fractions_iff.mp (o.bounded 0)
    omega
  have lr : (l:ℝ)<(r:ℝ) := by exact_mod_cast o.strict (Nat.lt_succ_self i) hi
  have lx : (l:ℝ)<x := by dsimp [x]; linarith
  have xr : x<(r:ℝ) := by dsimp [x]; linarith
  have l0 : (0:ℝ)≤l := by exact_mod_cast (fractions_bounds (o.bounded i)).1
  have r1 : (r:ℝ)≤1 := by exact_mod_cast (fractions_bounds (o.bounded (i+1))).2
  obtain ⟨g,ga,gl,gr,gb⟩ := gaps_cover_unit hp (show x ∈ Set.Icc 0 1 from ⟨l0.trans lx.le,xr.le.trans r1⟩)
  let A := ratFrac g.a g.q
  let B := ratFrac g.b g.r
  have am : A ∈ fractions P := ratFrac_mem g.hq g.q_le ga (gl.trans (gr.trans gb))
  have bm : B ∈ fractions P := ratFrac_mem g.hr g.r_le (ga.trans (gl.trans gr)) gb
  rw [frac_as_rat] at gl
  rw [frac_as_rat] at gr
  change (A:ℝ)≤x at gl
  change x≤(B:ℝ) at gr
  have gn (v : ℚ) (hv : v∈fractions P) : ¬((A:ℝ)<(v:ℝ) ∧ (v:ℝ)<(B:ℝ)) := by
    obtain ⟨d,hd,hp,c,_,rfl⟩ := mem_fractions_iff.mp hv
    simpa [A,B,ratFrac,frac] using g.no_between (c := (c:ℤ)) hd hp
  have on (v : ℚ) (hv : v∈fractions P) : ¬((l:ℝ)<(v:ℝ) ∧ (v:ℝ)<(r:ℝ)) := by
    exact_mod_cast o.no_intermediate hi hv
  have al : (A:ℝ)=(l:ℝ) := by
    apply le_antisymm
    · by_contra! h
      exact on A am ⟨h, gl.trans_lt xr⟩
    · by_contra! h
      exact gn l (o.bounded _) ⟨h, lx.trans_le gr⟩
  have br : (B:ℝ)=(r:ℝ) := by
    apply le_antisymm
    · by_contra! h
      exact gn r (o.bounded _) ⟨gl.trans_lt xr,h⟩
    · by_contra! h
      exact on B bm ⟨lx.trans_le gr,h⟩
  have eq1 : A=l := by exact_mod_cast al
  have eq2 : B=r := by exact_mod_cast br
  have hA := rational_data g.hq (show IsCoprime g.a (g.q:ℤ) from
    ⟨-(g.r:ℤ),g.b,by linear_combination g.det⟩)
  have hB := rational_data g.hr (show IsCoprime g.b (g.r:ℤ) from
    ⟨(g.q:ℤ),-g.a,by linear_combination g.det⟩)
  change A.num=g.a ∧ A.den=g.q at hA
  change B.num=g.b ∧ B.den=g.r at hB
  rw [eq1] at hA
  rw [eq2] at hB
  exact ⟨g,hA.1.symm,hA.2.symm,hB.1.symm,hB.2.symm⟩

theorem Order.exact_offsets {P : ℕ} (o : Order P) {i : ℕ} (hi : i<o.last) :
    let q := (o.center i).den
    let r := (o.center (i+1)).den
    o.cut (i+1) - (o.center i:ℝ) = 1 / ((q:ℝ)*(q+r)) ∧
    (o.center (i+1):ℝ) - o.cut (i+1) = 1 / ((r:ℝ)*(q+r)) := by
  obtain ⟨g,ha,hq,hb,hr⟩ := o.consecutive_gap hi
  have offs := mediant_offsets g.hq g.hr g.det
  rw [ha,hq,hb,hr] at offs
  rw [o.cut_succ hi, mediant_formula]
  simpa [frac, Rat.cast_def, Int.cast_add, Nat.cast_add] using offs

end OMA.DaviesFarey

end

/- Source module FareyPeriodicPartition. -/
section

namespace OMA.DaviesFarey

open Finset MeasureTheory

noncomputable def endWidth (P : ℕ) : ℝ := 1/((P:ℝ)+1)

theorem Order.first_cut {P : ℕ} (o : Order P) : o.cut 1=endWidth P := by
  obtain ⟨g,ha,hq,hb,hr⟩ := o.consecutive_gap o.positive
  have q1 : g.q=1 := by simpa [o.first_eq] using hq
  have rP : g.r=P := by have hm := g.maximal; have hu := g.r_le; omega
  have small : (o.center 1).den=P := hr.symm.trans rP
  have eq := (o.exact_offsets o.positive).1
  simpa [o.first_eq,small,endWidth,add_comm] using eq

theorem Order.last_cut {P : ℕ} (o : Order P) : (1:ℝ)-o.cut o.last=endWidth P := by
  let j := o.last-1
  have hj : j+1=o.last := by have := o.positive; dsimp [j]; omega
  have jl : j<o.last := by omega
  obtain ⟨g,ha,hq,hb,hr⟩ := o.consecutive_gap jl
  have r1 : g.r=1 := by simpa [hj,o.last_eq] using hr
  have qP : g.q=P := by have hm := g.maximal; have hu := g.q_le; omega
  have small : (o.center j).den=P := hq.symm.trans qP
  have eq := (o.exact_offsets jl).2
  simpa [hj,o.last_eq,small,endWidth,add_comm] using eq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The cells at the represented endpoints of the period combine into the unique q=1 cell. -/
theorem Order.periodic_integral {P : ℕ} (o : Order P) {f : ℝ → E}
    (hper : Function.Periodic f 1) (hf : IntervalIntegrable f volume 0 1) :
    (∫ x in (0:ℝ)..1, f x) = (∫ β in -endWidth P..endWidth P, f β) +
    ∑ i ∈ Ioo 0 o.last, ∫ β in (o.cut i-(o.center i:ℝ))..(o.cut (i+1)-(o.center i:ℝ)),
      f (β+(o.center i:ℝ)) := by
  let A (i : ℕ) := ∫ β in (o.cut i-(o.center i:ℝ))..(o.cut (i+1)-(o.center i:ℝ)),
      f (β+(o.center i:ℝ))
  have z : A 0=∫ β in (0:ℝ)..endWidth P, f β := by simp [A,o.first_cut]
  have top : A o.last=∫ β in -endWidth P..(0:ℝ), f β := by
    have neg : o.cut o.last - 1 = -endWidth P := by linarith [o.last_cut]
    have shift : ∀ β, f (β+1)=f β := hper
    simp only [A,o.last_eq,Rat.cast_one,o.cut_end,sub_self,neg,shift]
  have bound (a b : ℝ) := hper.intervalIntegrable₀ (by norm_num : (1:ℝ)≠0) hf a b
  have joined := intervalIntegral.integral_add_adjacent_intervals
    (bound (-endWidth P) 0) (bound 0 (endWidth P))
  have inner : Ico 1 o.last = Ioo 0 o.last := by ext i; simp only [mem_Ico,mem_Ioo]; omega
  have mid : ∑ i ∈ range o.last, A i = A 0 + ∑ i ∈ Ioo 0 o.last, A i := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot o.positive, inner]
  calc
    _ = ∑ i ∈ range (o.last+1), A i := o.integral_eq_sum hf
    _ = A 0 + (∑ i ∈ Ioo 0 o.last, A i) + A o.last := by rw [sum_range_succ,mid]
    _ = _ := by rw [z,top,← joined]; abel

end OMA.DaviesFarey

end

/- Source module FareyCellWidths. -/
section

namespace OMA.DaviesFarey

/-- Unit supplied by the canonical reduced numerator and denominator. -/
def numeratorUnit (x : ℚ) : (ZMod x.den)ˣ := ZMod.unitOfCoprime x.num.natAbs x.reduced

theorem numeratorUnit_val {x : ℚ} (h : 0≤x) : (numeratorUnit x:ZMod x.den)=(x.num : ZMod x.den) := by
  have hn := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h)
  rw [numeratorUnit, ZMod.coe_unitOfCoprime, ← Int.cast_natCast, hn]

noncomputable def sideWidth (P : ℕ) (x : ℚ) (left : Bool) : ℝ :=
  mediantRadius x.den (neighborDen P (signedInverse left (numeratorUnit x)))

theorem Order.neighbor_dens {P : ℕ} (o : Order P) {i : ℕ} (hi : i<o.last) :
    let x := o.center i
    let y := o.center (i+1)
    neighborDen P (signedInverse false (numeratorUnit x)) = y.den ∧
    neighborDen P (signedInverse true (numeratorUnit y)) = x.den := by
  obtain ⟨g,ha,hq,hb,hr⟩ := o.consecutive_gap hi
  let x := o.center i
  let y := o.center (i+1)
  have xs : x.den ≤ P := hq ▸ g.q_le
  have ys : y.den ≤ P := hr ▸ g.r_le
  have big : P < x.den+y.den := by simpa only [hq,hr] using g.maximal
  have xp := x.den_pos
  have yp := y.den_pos
  have e : y.num*(x.den:ℤ)-x.num*y.den=1 := by simpa only [ha,hb,hq,hr] using g.det
  have lr := congrArg (Int.castRingHom (ZMod x.den)) e
  simp only [map_sub,map_mul,map_natCast,map_one,ZMod.natCast_self,mul_zero,zero_sub] at lr
  have rl := congrArg (Int.castRingHom (ZMod y.den)) e
  simp only [map_sub,map_mul,map_natCast,map_one,ZMod.natCast_self,mul_zero,sub_zero] at rl
  have xx : 0≤x := (fractions_bounds (o.bounded i)).1
  have yy : 0≤y := (fractions_bounds (o.bounded (i+1))).1
  constructor
  · apply neighborDen_unique xs _ (by omega) ys
    apply (numeratorUnit x).mulLeft_bijective.injective
    change (numeratorUnit x : ZMod x.den) * (y.den : ZMod x.den) =
      (numeratorUnit x : ZMod x.den) * signedInverse false (numeratorUnit x)
    rw [mul_signedInverse, numeratorUnit_val xx]
    exact neg_eq_iff_eq_neg.mp lr
  · apply neighborDen_unique ys _ (by omega) xs
    apply (numeratorUnit y).mulLeft_bijective.injective
    change (numeratorUnit y : ZMod y.den) * (x.den : ZMod y.den) =
      (numeratorUnit y : ZMod y.den) * signedInverse true (numeratorUnit y)
    rw [mul_signedInverse,numeratorUnit_val yy]
    exact rl

theorem Order.interior_limits {P : ℕ} (o : Order P) {i : ℕ} (h0 : 0 < i) (hP : i < o.last) :
    o.cut i-(o.center i:ℝ) = -sideWidth P (o.center i) true ∧
    o.cut (i+1)-(o.center i:ℝ) = sideWidth P (o.center i) false := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  have hl : j<o.last := by omega
  have L := (o.exact_offsets hl).2
  have R := (o.exact_offsets hP).1
  constructor
  · unfold sideWidth mediantRadius
    rw [(o.neighbor_dens hl).2, add_comm ((o.center (j+1)).den:ℝ)]
    linarith
  · unfold sideWidth mediantRadius
    rw [(o.neighbor_dens hP).1]
    exact R

end OMA.DaviesFarey

end

/- Source module FareyUnitIndex. -/
section

namespace OMA.DaviesFarey

open Finset

abbrev DenIndex (P : ℕ) := ↥(Icc 2 P)

instance {P : ℕ} (q : DenIndex P) : NeZero q.val :=
  ⟨by have h := (mem_Icc.mp q.property).1; omega⟩

abbrev UnitIndex (P : ℕ) := (q : DenIndex P) × (ZMod q.val)ˣ
abbrev InteriorValue (P : ℕ) := ↥((fractions P).filter (fun x => 0<x ∧ x<1))

/-- The unit numerator is the canonical nonnegative representative, already reduced. -/
def unitCenter {P : ℕ} (q : DenIndex P) (u : (ZMod q.val)ˣ) : ℚ :=
  ⟨Int.ofNat (u : ZMod q.val).val, q.val, NeZero.ne _, ZMod.val_coe_unit_coprime u⟩

theorem unitCenter_eq_div {P : ℕ} (q : DenIndex P) (u : (ZMod q.val)ˣ) :
    unitCenter q u = ((u : ZMod q.val).val : ℚ)/(q.val:ℚ) := by
  calc
    _ = ((unitCenter q u).num:ℚ)/(unitCenter q u).den := (Rat.num_div_den _).symm
    _ = _ := by
      exact congrArg (fun z : ℚ => z/(q.val:ℚ)) (Int.cast_natCast (R:=ℚ) (u:ZMod q.val).val)

@[simp] theorem unitCenter_unit {P : ℕ} (q : DenIndex P) (u : (ZMod q.val)ˣ) :
    ZMod.unitOfCoprime (unitCenter q u).num.natAbs (unitCenter q u).reduced = u :=
  Units.ext (ZMod.natCast_zmod_val _)

private def unitValue {P : ℕ} (v : UnitIndex P) : InteriorValue P := by
  let q := v.1
  let u := v.2
  let a := (u : ZMod q.val).val
  have qa := mem_Icc.mp q.property
  have aq : a<q.val := ZMod.val_lt _
  have az : 0<a := by
    have H := ZMod.val_coe_unit_coprime u
    change a.Coprime q.val at H
    by_contra! h
    rw [Nat.le_zero.mp h, Nat.coprime_zero_left] at H
    omega
  have qp : (0:ℚ)<q.val := by exact_mod_cast (by omega : 0<q.val)
  refine ⟨unitCenter q u,mem_filter.mpr ⟨?_,?_,?_⟩⟩
  · exact mem_fractions_iff.mpr ⟨q.val,by omega,qa.2,a,aq.le,(unitCenter_eq_div q u).symm⟩
  · rw [unitCenter_eq_div]
    exact div_pos (by exact_mod_cast az) qp
  · rw [unitCenter_eq_div,div_lt_one qp]
    exact_mod_cast aq

private theorem unitValue_injective {P : ℕ} : Function.Injective (unitValue (P:=P)) := by
  rintro ⟨⟨q,hq⟩,u⟩ ⟨⟨r,hr⟩,v⟩ h
  have eq := congrArg Subtype.val h
  have den : q=r := congrArg Rat.den eq
  subst r
  let : NeZero q := ⟨by have h := (mem_Icc.mp hq).1; omega⟩
  have num : (((u:ZMod q).val):ℤ)=(v:ZMod q).val := congrArg Rat.num eq
  have uv : u=v := Units.ext (ZMod.val_injective q (by exact_mod_cast num))
  subst v
  rfl

theorem den_bound_of_mem {P : ℕ} {x : ℚ} (hx : x∈fractions P) : x.den ≤ P := by
  obtain ⟨d,hd,hdP,a,_,rfl⟩ := mem_fractions_iff.mp hx
  have D := Rat.den_dvd (a:ℤ) (d:ℤ)
  rw [Rat.divInt_eq_div,Int.cast_natCast,Int.cast_natCast] at D
  exact (Nat.le_of_dvd hd (Int.natCast_dvd_natCast.mp D)).trans hdP

private theorem unitValue_surjective {P : ℕ} : Function.Surjective (unitValue (P:=P)) := by
  rintro ⟨x,hx⟩
  obtain ⟨mem,lo,hi⟩ := mem_filter.mp hx
  have xpos : 0<x.num := Rat.num_pos.mpr lo
  have xden : (0:ℚ) < x.den := by exact_mod_cast x.den_pos
  have small : x.num<(x.den:ℤ) := by
    have H : (x.num:ℚ)/(x.den:ℚ) < 1 := by simpa only [Rat.num_div_den] using hi
    exact_mod_cast (div_lt_one xden).mp H
  have absx : (x.num.natAbs:ℤ)=x.num := Int.natAbs_of_nonneg xpos.le
  have aq : x.num.natAbs<x.den := by exact_mod_cast (absx.trans_lt small)
  let q : DenIndex P := ⟨x.den,mem_Icc.mpr ⟨by omega,den_bound_of_mem mem⟩⟩
  let u : (ZMod q.val)ˣ := ZMod.unitOfCoprime x.num.natAbs x.reduced
  refine ⟨⟨q,u⟩,Subtype.ext ?_⟩
  change unitCenter q u=x
  apply Rat.ext
  · change ((ZMod.unitOfCoprime x.num.natAbs x.reduced : ZMod x.den).val:ℤ) = x.num
    rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt aq,absx]
  · rfl

noncomputable def unitValues (P : ℕ) : UnitIndex P ≃ InteriorValue P :=
  Equiv.ofBijective unitValue ⟨unitValue_injective,unitValue_surjective⟩

abbrev InnerIndex {P : ℕ} (o : Order P) := ↥(Ioo 0 o.last)

private def Order.innerValue {P : ℕ} (o : Order P) (i : InnerIndex o) : InteriorValue P :=
  ⟨o.center i.val, by
    obtain ⟨hi,hj⟩ := mem_Ioo.mp i.property
    exact mem_filter.mpr ⟨o.bounded _,o.first_eq ▸ o.strict hi hj.le,
      o.last_eq ▸ o.strict hj le_rfl⟩⟩

private theorem Order.innerValue_bijective {P : ℕ} (o : Order P) :
    Function.Bijective o.innerValue := by
  constructor
  · intro a b eq
    have he : o.center a.val = o.center b.val := congrArg Subtype.val eq
    apply Subtype.ext
    rcases lt_trichotomy a.val b.val with hl|heq|hr
    · exact False.elim ((o.strict hl (mem_Ioo.mp b.property).2.le).ne he)
    · exact heq
    · exact False.elim ((o.strict hr (mem_Ioo.mp a.property).2.le).ne he.symm)
  · rintro ⟨x,hx⟩
    obtain ⟨hm,hl,hr⟩ := mem_filter.mp hx
    obtain ⟨i,hi,ei⟩ := o.exhaustive x hm
    have nz : i≠0 := by rintro rfl; rw [o.first_eq] at ei; linarith
    have ne : i≠o.last := by rintro rfl; rw [o.last_eq] at ei; linarith
    exact ⟨⟨i,mem_Ioo.mpr ⟨Nat.pos_of_ne_zero nz,lt_of_le_of_ne hi ne⟩⟩,Subtype.ext ei⟩

noncomputable def Order.interiorUnits {P : ℕ} (o : Order P) : InnerIndex o ≃ UnitIndex P :=
  (Equiv.ofBijective o.innerValue o.innerValue_bijective).trans (unitValues P).symm

theorem Order.interiorUnits_center {P : ℕ} (o : Order P) (i : InnerIndex o) :
    unitCenter (o.interiorUnits i).1 (o.interiorUnits i).2 = o.center i.val := by
  have eq := (unitValues P).apply_symm_apply (o.innerValue i)
  exact congrArg Subtype.val eq

theorem Order.sum_interior_units {P : ℕ} (o : Order P) {E : Type*} [AddCommMonoid E] (f : ℚ→E) :
    ∑ i ∈ Ioo 0 o.last, f (o.center i) = ∑ q : DenIndex P, ∑ u : (ZMod q.val)ˣ, f (unitCenter q u) := by
  classical
  rw [← Finset.sum_attach (f := fun i => f (o.center i)), ← Fintype.sum_sigma']
  exact Fintype.sum_equiv o.interiorUnits _ _ (fun i => congrArg f (o.interiorUnits_center i).symm)

end OMA.DaviesFarey

end

/- Source module FareyDissection. -/
section

namespace OMA.DaviesFarey

open Finset MeasureTheory

abbrev PosDenIndex (P : ℕ) := ↥(Icc 1 P)

instance {P : ℕ} (q : PosDenIndex P) : NeZero q.val :=
  ⟨by have h := (mem_Icc.mp q.property).1; omega⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def ratCell (P : ℕ) (f : ℝ→E) (x : ℚ) : E :=
  ∫ β in -sideWidth P x true..sideWidth P x false, f (β+(x:ℝ))

noncomputable def unitDenTerm (P : ℕ) (f : ℝ→E) (q : ℕ) : E :=
  if hz : q=0 then 0 else
    letI : NeZero q := ⟨hz⟩
    ∑ a : (ZMod q)ˣ, ∫ β in (cellLeft P a)..(cellRight P a), f (β+((a:ZMod q).val:ℝ)/q)

theorem unitDenTerm_pos {q : ℕ} [NeZero q] (P : ℕ) (f : ℝ→E) :
    unitDenTerm P f q =
    ∑ a : (ZMod q)ˣ, ∫ β in (cellLeft P a)..(cellRight P a), f (β+((a:ZMod q).val:ℝ)/q) := by
  simp only [unitDenTerm, NeZero.ne q, ↓reduceDIte]

theorem unitDenTerm_one (P : ℕ) (f : ℝ→E) :
    unitDenTerm P f 1 = ∫ β in -endWidth P..endWidth P, f β := by
  rw [unitDenTerm_pos]
  let : Unique (ZMod 1)ˣ := Unique.mk' _
  rw [Fintype.sum_unique]
  have hv : ((default : (ZMod 1)ˣ) : ZMod 1).val=0 := by have := ZMod.val_lt ((default : (ZMod 1)ˣ) : ZMod 1); omega
  rw [hv]
  simp [cellLeft,cellRight,neighborDen_one,mediantRadius,endWidth,add_comm]

private theorem ratCell_unit {P : ℕ} (q : DenIndex P) (a : (ZMod q.val)ˣ) (f : ℝ→E) :
    ratCell P f (unitCenter q a) =
    ∫ β in (cellLeft P a)..(cellRight P a), f (β+((a:ZMod q.val).val:ℝ)/q.val) := by
  have left : -sideWidth P (unitCenter q a) true=cellLeft P a := by
    simp only [sideWidth,cellLeft,numeratorUnit,unitCenter_unit]
    rfl
  have right : sideWidth P (unitCenter q a) false=cellRight P a := by
    simp only [sideWidth,cellRight,numeratorUnit,unitCenter_unit]
    rfl
  rw [ratCell,left,right,unitCenter_eq_div]
  push_cast
  rfl

/-- The exact circle-method dissection over all denominators and reduced numerators. -/
theorem periodic_dissection (P : ℕ) (hP : 0<P) {f : ℝ→E}
    (hper : Function.Periodic f 1) (hf : IntervalIntegrable f volume 0 1) :
    (∫ x in (0:ℝ)..1, f x) =
      ∑ q : PosDenIndex P, ∑ a : (ZMod q.val)ˣ, ∫ β in (cellLeft P a)..(cellRight P a),
        f (β+((a:ZMod q.val).val:ℝ)/q.val) := by
  let o := order P hP
  have introCells : (∑ i ∈ Ioo 0 o.last, ∫ β in (o.cut i-(o.center i:ℝ))..(o.cut (i+1)-(o.center i:ℝ)),
      f (β+(o.center i:ℝ))) = ∑ i ∈ Ioo 0 o.last, ratCell P f (o.center i) := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨lo,high⟩ := mem_Ioo.mp hi
    obtain ⟨L,R⟩ := o.interior_limits lo high
    rw [ratCell,L,R]
  have posCells : (∑ i ∈ Ioo 0 o.last, ratCell P f (o.center i)) =
      ∑ q ∈ Icc 2 P, unitDenTerm P f q := by
    rw [o.sum_interior_units, ← Finset.sum_coe_sort (Icc 2 P) (unitDenTerm P f)]
    apply sum_congr rfl
    intro q _
    rw [unitDenTerm_pos]
    exact sum_congr rfl (fun a _ => ratCell_unit q a f)
  have fin : Icc 1 P = insert 1 (Icc 2 P) := by ext q; simp only [mem_Icc,mem_insert]; omega
  have sep : (∑ q ∈ Icc 1 P, unitDenTerm P f q) =
      unitDenTerm P f 1 + ∑ q ∈ Icc 2 P, unitDenTerm P f q := by rw [fin,sum_insert (by simp)]
  calc
    _ = (∫ β in -endWidth P..endWidth P, f β) + _ := o.periodic_integral hper hf
    _ = ∑ q ∈ Icc 1 P, unitDenTerm P f q := by rw [introCells,posCells,sep,unitDenTerm_one]
    _ = _ := by
      rw [← Finset.sum_coe_sort (Icc 1 P) (unitDenTerm P f)]
      exact sum_congr rfl (fun q _ => unitDenTerm_pos P f)

end OMA.DaviesFarey

end

/- Source module FareyDenominatorTerm. -/
section

namespace OMA.DaviesFarey

open Finset MeasureTheory

noncomputable def groupedIntegrand (P q : ℕ) [NeZero q] (f : ℝ → ℂ) (β : ℝ) : ℂ :=
  ∑ a : (ZMod q)ˣ, cellWeight P β a * f (β+((a:ZMod q).val:ℝ)/q)

noncomputable def groupedTerm (P q : ℕ) (f : ℝ → ℂ) : ℂ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    ∫ β in (-commonRadius P q)..(commonRadius P q), groupedIntegrand P q f β

theorem groupedTerm_eq {q : ℕ} [NeZero q] (P : ℕ) (f : ℝ → ℂ) :
    groupedTerm P q f =
      ∫ β in (-commonRadius P q)..(commonRadius P q), groupedIntegrand P q f β := by
  simp only [groupedTerm, NeZero.ne q, ↓reduceDIte]

theorem groupedTerm_of_unit_cells {P q : ℕ} [NeZero q] (hq : q ≤ P) {f : ℝ → ℂ} (hf : Continuous f) :
    (∑ a : (ZMod q)ˣ, ∫ β in (cellLeft P a)..(cellRight P a),
      f (β+((a:ZMod q).val:ℝ)/q)) = groupedTerm P q f := by
  rw [groupedTerm_eq]
  exact grouped_unit_cells hq _ (fun _ => hf.comp (continuous_id.add continuous_const))

end OMA.DaviesFarey

end

/- Source module FareyGroupedDissection. -/
section

namespace OMA.DaviesFarey

open MeasureTheory Finset

/-- Exact order-P Farey dissection over one period. Each denominator has one fixed
offset interval and an explicit cyclic interval applied to the inverse numerator. -/
theorem periodic_integral_grouped (P : ℕ) (hP : 0<P) {f : ℝ → ℂ}
    (hper : Function.Periodic f 1) (hf : Continuous f) :
    (∫ x in (0:ℝ)..1, f x) = ∑ q ∈ Finset.Icc 1 P, groupedTerm P q f := by
  rw [periodic_dissection P hP hper (hf.intervalIntegrable 0 1)]
  calc
    _ = ∑ q : PosDenIndex P, groupedTerm P q.val f := by
      apply Finset.sum_congr rfl
      intro q _
      exact groupedTerm_of_unit_cells (Finset.mem_Icc.mp q.property).2 hf
    _ = _ := Finset.sum_coe_sort (Finset.Icc 1 P) (fun q => groupedTerm P q f)

end OMA.DaviesFarey

end

/- Source module RegisteredFourSquaresMinor. -/
section

/-! The complete four-square minor-arc estimate on odd prime-square shells. -/

namespace OMA.DaviesAssembly

open Finset MeasureTheory OMA.DaviesFarey

theorem actual_four_square_cells : CellIntegralBound := by
  obtain ⟨K,hK,bounds⟩ := rowIntegral_bound
  refine ⟨K,hK,?_⟩
  intro p hp _ θ
  let f := shellIntegrand p θ
  refine ⟨fun q => groupedTerm p q f, periodic_integral_grouped p hp.pos
    (shellIntegrand_periodic p θ) (shellIntegrand_continuous hp.pos θ), ?_⟩
  intro q hq
  obtain ⟨hq0,hqp⟩ := Finset.mem_Icc.mp hq
  let : NeZero q := ⟨by omega⟩
  change ‖groupedTerm p q f‖/(p:ℝ)^2 ≤ _
  rw [groupedTerm_eq (q:=q) p f]
  exact bounds p q hp.pos hqp θ

theorem registered_four_square_minor :
    OMA.DaviesDirectRotation.H1 :=
  actual_minor_of_cell_integrals actual_four_square_cells

end OMA.DaviesAssembly

end

end

theorem OMA.solution : OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.H2 :=
  _root_.OMA.DaviesDirectRotation.main _root_.OMA.DaviesAssembly.registered_four_square_minor
    _root_.Davies704ShellR2.Child.uniform_shell_cubature
