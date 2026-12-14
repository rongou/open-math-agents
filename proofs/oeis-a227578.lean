import OMAStatements.S_oeis_a227578
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


-- Credit: @minimumnz
/-!
# Sorted arbitrary-jump paths in every fixed dimension
The rectangular dual Grothendieck coincidence identity yields the polynomial
S^k product_i(S+z_i)^(n-1), S=sum_i z_i. Its rectangular Schur coefficient
is precisely the path count. The Weyl integral has one maximum modulo common
rotation. This reduction proves the Gaussian integral transfer, the full
Vandermonde scaling, positivity and the exponent for all dimensions.
Desk note #527069 gives the counting identity and the explicit leading constant.
Reference: D. Yeliussizov, Algebraic Combinatorics 4 (2021), Lemma 3.4.
-/
namespace OMA.R_oeis_a227578_R1

open MeasureTheory Filter Set Finset OMA.S_oeis_a227578
open scoped Topology BigOperators

/-- Weyl coefficient formula for the squarefree rectangular path count. -/
def H1 : Prop := by
  classical
  let angle {d : ℕ} (x : Fin d → ℝ) : Fin (d+1) → ℝ := Fin.cases 0 x
  let z {d : ℕ} (x : Fin d → ℝ) (i : Fin (d+1)) : ℂ := Complex.exp (Complex.I * angle x i)
  let sumz {d : ℕ} (x : Fin d → ℝ) : ℂ := ∑ i, z x i
  let phase {d : ℕ} (x : Fin d → ℝ) : ℂ := ∏ i, z x i
  let B {d : ℕ} (x : Fin d → ℝ) : ℂ := (sumz x / (d+1:ℂ))^(d+1) / phase x
  let Q {d : ℕ} (x : Fin d → ℝ) : ℂ := (∏ i, (sumz x+z x i)/(d+2:ℂ)) / phase x
  let weight {d : ℕ} (x : Fin d → ℝ) : ℝ :=
    ∏ i, ∏ j ∈ (univ.erase i), ‖z x i-z x j‖
  let domain (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ i, |x i| ≤ Real.pi}
  let core {d : ℕ} (n : ℕ) (x : Fin d → ℝ) : ℝ :=
    (domain d).indicator (fun y => weight y * (B y * Q y^(n-1)).re) x
  exact ∀ d n : ℕ, 0<n → (A n (d+1):ℝ)/(d+2:ℝ)^((d+1)*n) =
    ((d+1:ℝ)/(d+2))^(d+1) / (((d+1).factorial:ℝ) * (2*Real.pi)^d) * ∫ x : Fin d → ℝ, core n x

/-- Centered second-order expansion of the explicit characteristic function. -/
def H2 : Prop := by
  classical
  let angle {d : ℕ} (x : Fin d → ℝ) : Fin (d+1) → ℝ := Fin.cases 0 x
  let z {d : ℕ} (x : Fin d → ℝ) (i : Fin (d+1)) : ℂ := Complex.exp (Complex.I * angle x i)
  let sumz {d : ℕ} (x : Fin d → ℝ) : ℂ := ∑ i, z x i
  let phase {d : ℕ} (x : Fin d → ℝ) : ℂ := ∏ i, z x i
  let Q {d : ℕ} (x : Fin d → ℝ) : ℂ := (∏ i, (sumz x+z x i)/(d+2:ℂ)) / phase x
  let h (d : ℕ) : ℝ := (d+1:ℝ)*(d+3)/(d+2)^2
  let var {d : ℕ} (x : Fin d → ℝ) : ℝ :=
    ∑ i, (angle x i - (∑ j, angle x j)/(d+1:ℝ))^2
  exact ∀ (d : ℕ) (x : Fin d → ℝ), Tendsto (fun n:ℕ =>
    (n:ℂ)*(Q ((Real.sqrt n)⁻¹ • x)-1)) atTop (𝓝 ((-h d * var x/2:ℝ):ℂ))

/-- An integrable envelope after square-root dilation. -/
def H3 : Prop := by
  classical
  let angle {d : ℕ} (x : Fin d → ℝ) : Fin (d+1) → ℝ := Fin.cases 0 x
  let z {d : ℕ} (x : Fin d → ℝ) (i : Fin (d+1)) : ℂ := Complex.exp (Complex.I * angle x i)
  let sumz {d : ℕ} (x : Fin d → ℝ) : ℂ := ∑ i, z x i
  let phase {d : ℕ} (x : Fin d → ℝ) : ℂ := ∏ i, z x i
  let B {d : ℕ} (x : Fin d → ℝ) : ℂ := (sumz x / (d+1:ℂ))^(d+1) / phase x
  let Q {d : ℕ} (x : Fin d → ℝ) : ℂ := (∏ i, (sumz x+z x i)/(d+2:ℂ)) / phase x
  let weight {d : ℕ} (x : Fin d → ℝ) : ℝ :=
    ∏ i, ∏ j ∈ (univ.erase i), ‖z x i-z x j‖
  let domain (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ i, |x i| ≤ Real.pi}
  let core {d : ℕ} (n : ℕ) (x : Fin d → ℝ) : ℝ :=
    (domain d).indicator (fun y => weight y * (B y * Q y^(n-1)).re) x
  exact ∀ d : ℕ, ∃ G : (Fin d → ℝ) → ℝ, Integrable G ∧ ∀ᶠ n : ℕ in atTop,
    ∀ x, ‖(Real.sqrt n)^((d+1)*d) * core n ((Real.sqrt n)⁻¹ • x)‖ ≤ G x

set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a227578.main := by
  classical
  intro exactCount quadratic envelope
  let angle {d : ℕ} (x : Fin d → ℝ) : Fin (d+1) → ℝ := Fin.cases 0 x
  let z {d : ℕ} (x : Fin d → ℝ) (i : Fin (d+1)) : ℂ := Complex.exp (Complex.I * angle x i)
  let sumz {d : ℕ} (x : Fin d → ℝ) : ℂ := ∑ i, z x i
  let phase {d : ℕ} (x : Fin d → ℝ) : ℂ := ∏ i, z x i
  let B {d : ℕ} (x : Fin d → ℝ) : ℂ := (sumz x / (d+1:ℂ))^(d+1) / phase x
  let Q {d : ℕ} (x : Fin d → ℝ) : ℂ := (∏ i, (sumz x+z x i)/(d+2:ℂ)) / phase x
  let var {d : ℕ} (x : Fin d → ℝ) : ℝ :=
    ∑ i, (angle x i - (∑ j, angle x j)/(d+1:ℝ))^2
  let h (d : ℕ) : ℝ := (d+1:ℝ)*(d+3)/(d+2)^2
  let delta {d : ℕ} (x : Fin d → ℝ) : ℝ :=
    ∏ i, ∏ j ∈ (univ.erase i), |angle x i-angle x j|
  let weight {d : ℕ} (x : Fin d → ℝ) : ℝ :=
    ∏ i, ∏ j ∈ (univ.erase i), ‖z x i-z x j‖
  let domain (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ i, |x i| ≤ Real.pi}
  let core {d : ℕ} (n : ℕ) (x : Fin d → ℝ) : ℝ :=
    (domain d).indicator (fun y => weight y * (B y * Q y^(n-1)).re) x

  have angle_cts {d} (i : Fin (d+1)) : Continuous (fun x : Fin d → ℝ => angle x i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [angle] using continuous_const (X := Fin d → ℝ) (y := (0:ℝ))
    · simpa [angle] using continuous_apply j

  have angle_smul {d} (x : Fin d → ℝ) (r : ℝ) (i : Fin (d+1)) :
      angle (r • x) i = r * angle x i := by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [angle, Pi.smul_apply]

  have delta_cts {d} : Continuous (@delta d) := by
    unfold delta
    exact continuous_finsetProd _ (fun i _ => continuous_finsetProd _ (fun j _ => ((angle_cts i).sub (angle_cts j)).abs))

  have var_cts {d} : Continuous (@var d) := by
    unfold var
    exact continuous_finsetSum _ (fun i _ => ((angle_cts i).sub ((continuous_finsetSum _ (fun j _ => angle_cts j)).div_const _)).pow 2)

  have z_cts {d} (i : Fin (d+1)) : Continuous (fun x : Fin d → ℝ => z x i) := by
    unfold z
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (angle_cts i)))

  have basic_cts {d} : Continuous (@B d) ∧ Continuous (@Q d) ∧ Continuous (@weight d) := by
    have hphase (x : Fin d → ℝ) : phase x ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => Complex.exp_ne_zero _)
    have zc := @z_cts d
    have sc : Continuous (@sumz d) := continuous_finsetSum _ (fun j _ => zc j)
    have pc : Continuous (@phase d) := continuous_finsetProd _ (fun j _ => zc j)
    refine ⟨((sc.div_const _).pow _).div pc hphase, ?_, ?_⟩
    · exact (continuous_finsetProd _ (fun i _ => (sc.add (zc i)).div_const _)).div pc hphase
    · exact continuous_finsetProd _ (fun i _ => continuous_finsetProd _ (fun j _ => ((zc i).sub (zc j)).norm))

  have core_meas {d} (n : ℕ) : Measurable (@core d n) := by
    obtain ⟨bc,qc,wc⟩ := @basic_cts d
    have hc : Continuous (fun x : Fin d → ℝ => weight x * (B x * Q x^(n-1)).re) :=
      wc.mul (Complex.continuous_re.comp (bc.mul (qc.pow _)))
    have hd : MeasurableSet (domain d) := by
      unfold domain
      simp only [ofPred_forall]
      exact MeasurableSet.iInter (fun i => (isClosed_le (continuous_abs.comp (continuous_apply i)) continuous_const).measurableSet)
    exact hc.measurable.indicator hd

  have delta_good {d} : ∃ x : Fin d → ℝ, delta x ≠ 0 := by
    let x : Fin d → ℝ := fun i => (i.val+1 : ℕ)
    have he (i : Fin (d+1)) : angle x i = (i.val : ℝ) := by
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [angle,x]
    refine ⟨x, Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j hj => ?_))⟩
    rw [abs_ne_zero, he, he, sub_ne_zero]
    intro hij
    exact (mem_erase.mp hj).1 (Fin.ext (by exact_mod_cast hij.symm))

  have gaussian_positive {d} (hi : Integrable (fun x : Fin d → ℝ => delta x * Real.exp (-h d * var x/2))) :
      0 < ∫ x : Fin d → ℝ, delta x * Real.exp (-h d * var x/2) := by
    obtain ⟨x,hx⟩ := @delta_good d
    apply integral_pos_of_integrable_nonneg_nonzero (x := x) _ hi _ (mul_ne_zero hx (Real.exp_ne_zero _))
    · exact delta_cts.mul (Real.continuous_exp.comp ((continuous_const.mul var_cts).div_const _))
    · intro y
      exact mul_nonneg (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => abs_nonneg _) (Real.exp_pos _).le

  have inv_sqrt : Tendsto (fun n:ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

  have rescale_zero {d} (x : Fin d → ℝ) :
      Tendsto (fun n:ℕ => (Real.sqrt n)⁻¹ • x) atTop (𝓝 0) := by
    simpa using inv_sqrt.smul_const x

  have angle_chord (u v : ℝ) :
      Tendsto (fun n : ℕ => Real.sqrt n *
        ‖Complex.exp (Complex.I * ((Real.sqrt n)⁻¹*u : ℝ)) -
          Complex.exp (Complex.I * ((Real.sqrt n)⁻¹*v : ℝ))‖) atTop (𝓝 |u-v|) := by
    have deriv (a : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t*a:ℝ)))
        (Complex.I*a) 0 := by
      have h := ((hasDerivAt_id (0:ℝ)).mul_const a).ofReal_comp
      simpa using (h.const_mul Complex.I).cexp
    have h := ((deriv u).sub (deriv v)).tendsto_slope_zero_right
    have hpos : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨inv_sqrt, by
        filter_upwards [eventually_gt_atTop 0] with n hn
        exact inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hn))⟩
    have hh := (h.comp hpos).norm
    simpa [Function.comp_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      ← mul_sub, norm_mul, ← Complex.ofReal_sub] using hh

  have scaled_weight {d} (x : Fin d → ℝ) :
      Tendsto (fun n:ℕ => (Real.sqrt n)^((d+1)*d) * weight ((Real.sqrt n)⁻¹ • x)) atTop (𝓝 (delta x)) := by
    have hc (i j : Fin (d+1)) := angle_chord (angle x i) (angle x j)
    have ht := tendsto_finsetProd univ (fun i _ => tendsto_finsetProd (univ.erase i) (fun j _ => hc i j))
    apply ht.congr
    intro n
    simp only [weight,z,angle_smul,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem,
      Finset.mem_univ,Fintype.card_fin,Finset.card_univ,Nat.add_sub_cancel]
    rw [← pow_mul, Nat.mul_comm]

  have B_zero {d : ℕ} : B (0:Fin d → ℝ) = 1 := by
    have hv (i : Fin (d+1)) : angle (0:Fin d → ℝ) i = 0 :=
      Fin.cases rfl (fun _ => rfl) i
    simp [B,sumz,phase,z,hv,show (d:ℂ)+1 ≠ 0 from by exact_mod_cast Nat.succ_ne_zero d]

  have core_scaled_limit {d} (x : Fin d → ℝ)
      (hc : Tendsto (fun n:ℕ => Q ((Real.sqrt n)⁻¹ • x)^(n-1)) atTop
        (𝓝 (Real.exp (-h d * var x/2):ℂ))) :
      Tendsto (fun n:ℕ => (Real.sqrt n)^((d+1)*d) * core n ((Real.sqrt n)⁻¹ • x)) atTop
        (𝓝 (delta x * Real.exp (-h d * var x/2))) := by
    have hb := (@basic_cts d).1.continuousAt.tendsto.comp (rescale_zero x)
    rw [B_zero] at hb
    have he := (scaled_weight x).mul (Complex.continuous_re.continuousAt.tendsto.comp (hb.mul hc))
    simp only [one_mul, Complex.ofReal_re] at he
    have hd : domain d ∈ 𝓝 (0:Fin d → ℝ) := by
      change ∀ᶠ y : Fin d → ℝ in 𝓝 0, ∀ i, |y i| ≤ Real.pi
      apply Filter.eventually_all.mpr
      intro i
      have hh : Tendsto (fun y : Fin d → ℝ => |y i|) (𝓝 0) (𝓝 0) := by
        simpa [Function.comp_def] using ((continuous_abs.comp (continuous_apply i)).continuousAt (x := (0 : Fin d → ℝ))).tendsto
      exact (hh.eventually_lt_const Real.pi_pos).mono (fun _ q => q.le)
    apply he.congr'
    filter_upwards [(rescale_zero x).eventually hd] with n hn
    change _ = _ * (domain d).indicator _ _
    rw [Set.indicator_of_mem (show _ ∈ domain d from hn)]
    dsimp only [Function.comp_apply]
    ring


  have power_limit {q : ℕ → ℂ} {t : ℝ}
      (hq : Tendsto q atTop (𝓝 1)) (ht : Tendsto (fun n:ℕ => n*(q n-1)) atTop (𝓝 (t:ℂ))) :
      Tendsto (fun n:ℕ => (q n)^(n-1)) atTop (𝓝 (Real.exp t:ℂ)) := by
    have hn := Complex.tendsto_one_add_pow_exp_of_tendsto ht
    simp only [add_sub_cancel] at hn
    have hv := hn.div hq one_ne_zero
    rw [div_one, ← Complex.ofReal_exp] at hv
    apply hv.congr'
    filter_upwards [eventually_gt_atTop 0, hq.eventually_ne one_ne_zero] with n hn hne
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [pow_succ, hne]

  have Q_zero {d : ℕ} : Q (0:Fin d → ℝ) = 1 := by
    have hv (i : Fin (d+1)) : angle (0:Fin d → ℝ) i = 0 :=
      Fin.cases rfl (fun _ => rfl) i
    have hN : (d:ℂ)+2 ≠ 0 := by exact_mod_cast (by omega : d+2 ≠ 0)
    simp [Q,sumz,phase,z,hv,show (d:ℂ)+1+1 = (d:ℂ)+2 by ring,hN]

  have laplace_limit {d} 
      (second : ∀ x : Fin d → ℝ, Tendsto (fun n:ℕ => (n:ℂ)*(Q ((Real.sqrt n)⁻¹ • x)-1))
        atTop (𝓝 ((-h d * var x/2:ℝ):ℂ)))
      (major : ∃ G : (Fin d → ℝ) → ℝ, Integrable G ∧
        ∀ᶠ n : ℕ in atTop, ∀ x, ‖(Real.sqrt n)^((d+1)*d) * core n ((Real.sqrt n)⁻¹ • x)‖ ≤ G x) :
      ∃ c : ℝ, 0 < c ∧ Tendsto
        (fun n:ℕ => (n:ℝ)^(((d+1:ℝ)^2-1)/2) * ∫ x : Fin d → ℝ, core n x) atTop (𝓝 c) := by
    let F (n : ℕ) (x : Fin d → ℝ) := (Real.sqrt n)^((d+1)*d) * core n ((Real.sqrt n)⁻¹ • x)
    let L (x : Fin d → ℝ) := delta x * Real.exp (-h d * var x/2)
    have hF (x : Fin d → ℝ) : Tendsto (fun n => F n x) atTop (𝓝 (L x)) := by
      apply core_scaled_limit
      apply power_limit _ (second x)
      simpa only [Q_zero,Function.comp_def] using (@basic_cts d).2.1.continuousAt.tendsto.comp (rescale_zero x)
    obtain ⟨G,hG,hdom⟩ := major
    have hi : Integrable L := by
      have hc : Continuous L := delta_cts.mul (Real.continuous_exp.comp ((continuous_const.mul var_cts).div_const _))
      apply hG.mono' hc.aestronglyMeasurable (Eventually.of_forall (fun x => ?_))
      exact le_of_tendsto (hF x).norm (hdom.mono (fun n hn => hn x))
    refine ⟨∫ x, L x, gaussian_positive hi, ?_⟩
    have hm (n : ℕ) : AEStronglyMeasurable (F n) volume :=
      (measurable_const.mul ((core_meas n).comp (continuous_const_smul _).measurable)).aestronglyMeasurable
    have ht := tendsto_integral_filter_of_dominated_convergence G (Eventually.of_forall hm)
      (hdom.mono (fun _ hn => Eventually.of_forall hn)) hG (Eventually.of_forall hF)
    apply ht.congr
    intro n
    rw [show (∫ x, F n x) = (Real.sqrt n)^((d+1)*d) * ∫ x, core n ((Real.sqrt n)⁻¹ • x) from integral_const_mul _ _]
    rw [Measure.integral_comp_inv_smul_of_nonneg volume (core n) (Real.sqrt_nonneg _),
      Module.finrank_fin_fun, smul_eq_mul, ← mul_assoc, ← pow_add]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    congr 2
    push_cast
    ring
  intro k hk
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let F : ℝ := ((d+1:ℝ)/(d+2))^(d+1) / (((d+1).factorial:ℝ) * (2*Real.pi)^d)
  have hF : 0 < F := by dsimp [F]; positivity
  obtain ⟨c,hc,limit⟩ := laplace_limit (d := d) (quadratic d) (envelope d)
  refine ⟨F*c, mul_pos hF hc, Asymptotics.isEquivalent_of_tendsto_one ?_⟩
  have h := (limit.div_const c)
  rw [div_self hc.ne'] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have hbase : (0:ℝ)<(d+2:ℝ)^((d+1)*n) := by positivity
  have hpow : (0:ℝ)<(n:ℝ)^(((d+1:ℝ)^2-1)/2) := Real.rpow_pos_of_pos hN _
  have he : (A n (d+1):ℝ)/(d+2:ℝ)^((d+1)*n) = F*∫ x : Fin d → ℝ, core n x := exactCount d n hn
  change _ = (A n (d+1):ℝ) / (F*c * (((d+1:ℕ):ℝ)+1)^((d+1)*n) / (n:ℝ)^(((((d+1:ℕ):ℝ))^2-1)/2))
  push_cast
  rw [show (d:ℝ)+1+1=(d:ℝ)+2 by ring]
  rw [div_eq_iff hbase.ne'] at he
  rw [he]
  field_simp
  <;> ring

end OMA.R_oeis_a227578_R1


namespace OMACombCase1


/-!
For a weakly increasing point $p$, set $S=\sum_i X_i$ and take a matrix
with entries $X_i^{-j}u_i(p_j)$, where $u_i(0)=1$ and
$u_i(r+1)=S X_i^{-1}(1+S X_i^{-1})^r$. The constant Laurent coefficient
of its determinant times the Vandermonde determinant is $k!$ times
the path count. The jump sums telescope within each column.

Every monomial of this product has total degree zero, so integrating
the torus characters with the first angle fixed at zero selects
exactly its constant term. At a rectangular point, the factors
$u_i(n)$ can be taken out row by row to give the integrand in H1.
-/

open scoped BigOperators Pointwise
open Finset MeasureTheory Set
open OMA.S_oeis_a227578

namespace A227578

noncomputable section

/-- The Laurent variables and their inverses. -/
private abbrev L (k : ℕ) := AddMonoidAlgebra ℂ (Fin k → ℤ)

private def e {k : ℕ} (i : Fin k) : Fin k → ℤ := Pi.single i 1

private def X {k : ℕ} (i : Fin k) : L k := AddMonoidAlgebra.single (e i) 1

private def Y {k : ℕ} (i : Fin k) : L k := AddMonoidAlgebra.single (-e i) 1

private def S (k : ℕ) : L k := ∑ i, X i

private lemma XY {k : ℕ} (i : Fin k) : X i * Y i = 1 := by
  simp [X, Y, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]

private lemma XYpow {k : ℕ} (i : Fin k) (j : ℕ) :
    X i * Y i ^ (j + 1) = Y i ^ j := by
  rw [pow_succ', ← mul_assoc, XY, one_mul]

private def ct {k : ℕ} : L k →+ ℂ :=
  (Finsupp.applyAddHom 0).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

private def V {k : ℕ} : L k := (Matrix.vandermonde X).det

private lemma S_ne (d : ℕ) : S (d + 1) ≠ 0 := by
  intro h
  have hc := congrArg (fun f : L (d + 1) => f.coeff (e 0)) h
  simp only [S, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  rw [Finset.sum_eq_single 0] at hc
  · simp [X] at hc
  · intro j _ hj
    have hne : e j ≠ e 0 := by
      intro he
      have := congrFun he 0
      simp [e, Pi.single_eq_of_ne (Ne.symm hj)] at this
    simp [X, hne]
  · simp

private def t {k : ℕ} (i : Fin k) : L k := 1 + S k * Y i

private def u {k : ℕ} (i : Fin k) : ℕ → L k
  | 0 => 1
  | n + 1 => S k * Y i * t i ^ n

private def b {k : ℕ} (i : Fin k) : ℕ → L k
  | 0 => 0
  | n + 1 => t i ^ n

private lemma sum_u {k : ℕ} (i : Fin k) (m : ℕ) :
    ∑ r ∈ range m, u i r = b i m := by
  induction m with
  | zero => simp [b]
  | succ m ih =>
    rw [sum_range_succ, ih]
    cases m with
    | zero => simp [b, u]
    | succ m => simp only [b, u, t, pow_succ']; ring

private lemma sum_u_Ico {k : ℕ} (i : Fin k) {l m : ℕ} (h : l ≤ m) :
    ∑ r ∈ Ico l m, u i r = b i m - b i l := by
  rw [Finset.sum_Ico_eq_sub _ h, sum_u, sum_u]

private def M {k : ℕ} (p : Fin k → ℕ) : Matrix (Fin k) (Fin k) (L k) :=
  Matrix.of fun i j => Y i ^ j.val * u i (p j)

private def lower {d : ℕ} (p : Fin (d + 1) → ℕ) (j : Fin (d + 1)) : ℕ :=
  if h : j.val = 0 then 0 else p ⟨j.val - 1, by omega⟩

private lemma lower_le {d : ℕ} {p : Fin (d + 1) → ℕ} (hp : Monotone p) (j) :
    lower p j ≤ p j := by
  unfold lower
  split
  · exact Nat.zero_le _
  · exact hp (by change j.val - 1 ≤ j.val; omega)

private lemma admissible {d : ℕ} {p : Fin (d + 1) → ℕ} (hp : Monotone p)
    {j : Fin (d + 1)} {r : ℕ} (hr : r < p j) :
    Monotone (Function.update p j r) ↔ lower p j ≤ r := by
  constructor
  · intro h
    unfold lower
    split
    · exact Nat.zero_le _
    · rename_i hj
      let a : Fin (d + 1) := ⟨j.val - 1, by omega⟩
      have haj : a < j := by change j.val - 1 < j.val; omega
      simpa [Function.update_of_ne haj.ne] using h haj.le
  · intro h a c hac
    by_cases hac' : a = c
    · subst c
      rfl
    by_cases hjc : c = j
    · subst c
      have haj : a < j := lt_of_le_of_ne hac hac'
      have hj : j.val ≠ 0 := by have := haj; change a.val < j.val at this; omega
      rw [Function.update_self, Function.update_of_ne haj.ne]
      rw [lower, dif_neg hj] at h
      exact (hp (show a.val ≤ j.val - 1 from by
        change a.val < j.val at haj
        omega)).trans h
    · rw [Function.update_of_ne hjc]
      by_cases haj : a = j
      · subst a
        rw [Function.update_self]
        exact hr.le.trans (hp hac)
      · rw [Function.update_of_ne haj]
        exact hp hac

private lemma M_update {k : ℕ} (p : Fin k → ℕ) (j : Fin k) (r : ℕ) :
    M (Function.update p j r) =
      (M p).updateCol j (fun i => Y i ^ j.val * u i r) := by
  ext i a
  by_cases h : a = j
  · subst a
    simp [M]
  · simp [M, Function.update_of_ne h, Matrix.updateCol_ne h]

private lemma det_update_sum {k : ℕ} {α : Type*} (F : Matrix (Fin k) (Fin k) (L k))
    (j : Fin k) (s : Finset α) (c : α → Fin k → L k) :
    (F.updateCol j (∑ r ∈ s, c r)).det = ∑ r ∈ s, (F.updateCol j (c r)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Matrix.det_eq_zero_of_column_eq_zero (A := F.updateCol j 0) j (by simp)
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, Matrix.det_updateCol_add, ih]

/-- Summing the determinants with each column multiplied entrywise by $X_i$
multiplies the original determinant by $S$. -/
private lemma det_shift {k : ℕ} (F : Matrix (Fin k) (Fin k) (L k)) :
    ∑ j, (F.updateCol j (fun i => X i * F i j)).det = S k * F.det := by
  classical
  calc
    _ = ∑ σ : Equiv.Perm (Fin k), ∑ j,
        (↑(↑(Equiv.Perm.sign σ) : ℤ) : L k) * (X (σ j) * ∏ i, F (σ i) i) := by
      simp only [Matrix.det_apply']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [← Finset.prod_erase_mul univ (fun i => F.updateCol j
          (fun i => X i * F i j) (σ i) i) (Finset.mem_univ j),
        ← Finset.prod_erase_mul univ (fun i => F (σ i) i) (Finset.mem_univ j)]
      have he : ∏ i ∈ univ.erase j, F.updateCol j (fun i => X i * F i j) (σ i) i =
          ∏ i ∈ univ.erase j, F (σ i) i := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [Matrix.updateCol_ne (Finset.mem_erase.mp hi).1]
      rw [he, Matrix.updateCol_self]
      ring
    _ = _ := by
      rw [S, Matrix.det_apply', Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [← Finset.mul_sum, ← Finset.sum_mul, Equiv.sum_comp σ X]
      ring

private def boundary {d : ℕ} (p : Fin (d + 1) → ℕ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) (L (d + 1)) :=
  (M p).updateCol 0 X

private lemma det_step_col {d : ℕ} {p : Fin (d + 1) → ℕ} (hp : Monotone p)
    (j : Fin (d + 1)) :
    ((M p).updateCol j (fun i => X i * M p i j)).det =
      S (d + 1) * (∑ r ∈ Ico (lower p j) (p j), (M (Function.update p j r)).det) +
      (if j = 0 ∧ p j = 0 then (boundary p).det else 0) := by
  classical
  let c : Fin (d + 1) → L (d + 1) :=
    ∑ r ∈ Ico (lower p j) (p j), fun i => Y i ^ j.val * u i r
  have hc (i : Fin (d + 1)) :
      c i = Y i ^ j.val * (b i (p j) - b i (lower p j)) := by
    simp only [c, Finset.sum_apply, ← Finset.mul_sum, sum_u_Ico i (lower_le hp j)]
  simp_rw [M_update, ← det_update_sum]
  change _ = _ * ((M p).updateCol j c).det + _
  have split_col :
      (fun i => X i * M p i j) =
        S (d + 1) • c + fun i =>
          S (d + 1) * Y i ^ j.val * b i (lower p j) +
            if p j = 0 then X i * Y i ^ j.val else 0 := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc, M, Matrix.of_apply]
    cases h : p j with
    | zero => simp [u, b]; ring
    | succ m =>
      simp only [u, b, Nat.succ_ne_zero, if_false, add_zero]
      have hxy := XY i
      linear_combination Y i ^ j.val * S (d + 1) * t i ^ m * hxy
  rw [split_col, Matrix.det_updateCol_add, Matrix.det_updateCol_smul]
  congr 1
  by_cases hj : j = 0
  · subst j
    by_cases hz : p 0 = 0
    · simp [lower, b, hz, boundary]
    · simp [lower, b, hz, Matrix.det_eq_zero_of_column_eq_zero (0 : Fin (d + 1))]
  · have hjv : j.val ≠ 0 := by
      intro hh
      exact hj (Fin.ext hh)
    let a : Fin (d + 1) := ⟨j.val - 1, by omega⟩
    have haj : a < j := by change j.val - 1 < j.val; omega
    have hja : j.val = a.val + 1 := by change j.val = j.val - 1 + 1; omega
    rw [if_neg (fun h => hj h.1)]
    have hl : lower p j = p a := dif_neg hjv
    by_cases hz : p a = 0 ∧ p j ≠ 0
    · have hcol : (fun i => S (d + 1) * Y i ^ j.val * b i (lower p j) +
              if p j = 0 then X i * Y i ^ j.val else 0) = 0 := by
        funext i
        simp [hl, hz.1, hz.2, b]
      rw [hcol]
      exact Matrix.det_eq_zero_of_column_eq_zero j (by simp)
    · have hcol : (fun i => S (d + 1) * Y i ^ j.val * b i (lower p j) +
              if p j = 0 then X i * Y i ^ j.val else 0) = fun i => M p i a := by
        funext i
        rw [hl, hja]
        cases ha : p a with
        | zero =>
          have h : p j = 0 := by by_contra hn; exact hz ⟨ha, hn⟩
          simp [M, u, b, ha, h, XYpow]
        | succ m =>
          have ha' : 0 < p a := by omega
          have h := (ha'.trans_le (hp haj.le)).ne'
          simp [M, u, b, ha, h, pow_succ]
          ring
      rw [hcol, Matrix.det_updateCol_eq_zero haj.ne]

private def Supported {k : ℕ} (P : (Fin k → ℤ) → Prop) (f : L k) : Prop :=
  ∀ a ∈ f.coeff.support, P a

private lemma supported_single {k : ℕ} {P : (Fin k → ℤ) → Prop} {a : Fin k → ℤ}
    (h : P a) (c : ℂ) : Supported P (AddMonoidAlgebra.single a c) := by
  intro b hb
  obtain rfl : b = a := Finset.mem_singleton.mp (Finsupp.support_single_subset hb)
  exact h

private lemma supported_one {k : ℕ} {P : (Fin k → ℤ) → Prop} (h : P 0) :
    Supported P (1 : L k) :=
  supported_single h 1

private lemma Supported.add {k : ℕ} {P : (Fin k → ℤ) → Prop} {f g : L k}
    (hf : Supported P f) (hg : Supported P g) : Supported P (f + g) := by
  classical
  intro a ha
  have hm := Finsupp.support_add (show a ∈ (f.coeff + g.coeff).support from ha)
  exact (Finset.mem_union.mp hm).elim (hf a) (hg a)

private lemma supported_sum {k : ℕ} {P : (Fin k → ℤ) → Prop} {α : Type*}
    (s : Finset α) (f : α → L k) (h : ∀ i ∈ s, Supported P (f i)) :
    Supported P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Supported]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

private lemma Supported.mul {k : ℕ} {P Q R : (Fin k → ℤ) → Prop} {f g : L k}
    (hf : Supported P f) (hg : Supported Q g) (h : ∀ a b, P a → Q b → R (a + b)) :
    Supported R (f * g) := by
  classical
  intro c hc
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp
    (AddMonoidAlgebra.support_coeff_mul_subset f g hc)
  exact h a b (hf a ha) (hg b hb)

private lemma supported_prod {k : ℕ} {P : (Fin k → ℤ) → Prop} {α : Type*}
    (h0 : P 0) (ha : ∀ a b, P a → P b → P (a + b)) (s : Finset α)
    (f : α → L k) (h : ∀ i ∈ s, Supported P (f i)) :
    Supported P (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supported_one h0
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj)) ha

private lemma supported_pow {k : ℕ} {P : (Fin k → ℤ) → Prop}
    (h0 : P 0) (ha : ∀ a b, P a → P b → P (a + b)) {f : L k}
    (h : Supported P f) (n : ℕ) : Supported P (f ^ n) := by
  induction n with
  | zero => simpa using supported_one h0
  | succ n ih => rw [pow_succ]; exact ih.mul h ha

private def NonnegAt {k : ℕ} (i : Fin k) (f : L k) :=
  Supported (fun a => 0 ≤ a i) f

private lemma NonnegAt.mul {k : ℕ} {i : Fin k} {f g : L k}
    (hf : NonnegAt i f) (hg : NonnegAt i g) : NonnegAt i (f * g) :=
  Supported.mul hf hg (fun _ _ => add_nonneg)

private lemma NonnegAt.pow {k : ℕ} {i : Fin k} {f : L k}
    (hf : NonnegAt i f) (n : ℕ) : NonnegAt i (f ^ n) :=
  supported_pow (P := fun a => 0 ≤ a i) (le_refl 0) (fun _ _ => add_nonneg) hf n

private lemma nonneg_one {k : ℕ} (i : Fin k) : NonnegAt i 1 :=
  supported_one (le_refl 0)

private lemma nonneg_X {k : ℕ} (i j : Fin k) : NonnegAt i (X j) :=
  supported_single (by by_cases h : j = i <;> simp [e, h]) 1

private lemma nonneg_Y {k : ℕ} {i j : Fin k} (h : j ≠ i) : NonnegAt i (Y j) :=
  supported_single (by simp [e, h]) 1

private lemma nonneg_S {k : ℕ} (i : Fin k) : NonnegAt i (S k) :=
  supported_sum _ _ (fun j _ => nonneg_X i j)

private lemma nonneg_t {k : ℕ} {i j : Fin k} (h : j ≠ i) : NonnegAt i (t j) :=
  Supported.add (nonneg_one i) ((nonneg_S i).mul (nonneg_Y h))

private lemma nonneg_M {k : ℕ} (p : Fin k → ℕ) {i j : Fin k} (h : j ≠ i)
    (a : Fin k) : NonnegAt i (M p j a) := by
  unfold M
  refine ((nonneg_Y h).pow _).mul ?_
  cases p a with
  | zero => exact nonneg_one i
  | succ n => exact ((nonneg_S i).mul (nonneg_Y h)).mul ((nonneg_t h).pow n)

private lemma nonneg_cast {k : ℕ} (i : Fin k) (c : ℤ) : NonnegAt i (c : L k) := by
  rw [AddMonoidAlgebra.intCast_def]
  exact supported_single (P := fun a => 0 ≤ a i) (le_refl 0) _

private lemma nonneg_V {k : ℕ} (i : Fin k) : NonnegAt i (V : L k) := by
  unfold V
  rw [Matrix.det_apply']
  refine supported_sum _ _ fun σ _ => (nonneg_cast i _).mul ?_
  exact supported_prod (P := fun a => 0 ≤ a i) (le_refl 0) (fun _ _ => add_nonneg) _ _
    (fun j _ => (nonneg_X i (σ j)).pow j.val)

private lemma ct_mul_X {k : ℕ} {i : Fin k} {f : L k} (hf : NonnegAt i f) :
    ct (X i * f) = 0 := by
  have h : Supported (fun a => 1 ≤ a i) (X i * f) :=
    Supported.mul (supported_single (P := fun a => a i = 1) (by simp [e]) 1) hf
      (by intro a b ha hb; change 1 ≤ a i + b i; omega)
  apply Finsupp.notMem_support_iff.mp
  intro h0
  have := h 0 h0
  simp at this

/-- The extra determinant coming from a zero first coordinate has no constant
term after extracting a factor of $S$ from a positive coordinate. -/
private lemma boundary_factor {d : ℕ} {p : Fin (d + 1) → ℕ} {a : Fin (d + 1)}
    (ha : a ≠ 0) (m : ℕ) (hm : p a = m + 1) :
    ∃ B : L (d + 1), (boundary p).det = S (d + 1) * B ∧ ct (V * B) = 0 := by
  classical
  let c : Fin (d + 1) → L (d + 1) := fun i => Y i ^ a.val * (Y i * t i ^ m)
  let W := (boundary p).updateCol a c
  refine ⟨W.det, ?_, ?_⟩
  · rw [← Matrix.det_updateCol_smul]
    congr 1
    apply Matrix.ext
    intro i j
    by_cases hj : j = a
    · subst j
      simp [c, boundary, M, ha, hm, u, Matrix.updateCol_ne, mul_left_comm, mul_assoc]
    · simp [Matrix.updateCol_ne hj]
  · rw [Matrix.det_apply', Finset.mul_sum, map_sum]
    apply Finset.sum_eq_zero
    intro σ _
    have hW : ∏ j, W (σ j) j = (∏ j ∈ univ.erase 0, W (σ j) j) * X (σ 0) := by
      rw [← Finset.prod_erase_mul univ (fun j => W (σ j) j) (Finset.mem_univ 0)]
      simp [W, boundary, Matrix.updateCol_ne (Ne.symm ha)]
    rw [hW, show ∀ v s f x : L (d + 1), v * (s * (f * x)) = x * (v * (s * f)) by
      intros; ac_rfl]
    apply ct_mul_X
    refine (nonneg_V (σ 0)).mul ((nonneg_cast (σ 0) _).mul ?_)
    refine supported_prod (P := fun a => 0 ≤ a (σ 0)) (le_refl 0)
      (fun _ _ => add_nonneg) _ _ fun j hj => ?_
    have hj0 := (Finset.mem_erase.mp hj).1
    have hσ := σ.injective.ne hj0
    by_cases hja : j = a
    · subst j
      simp only [W, Matrix.updateCol_self, c]
      exact ((nonneg_Y hσ).pow _).mul ((nonneg_Y hσ).mul ((nonneg_t hσ).pow m))
    · rw [show W (σ j) j = M p (σ j) j by
        simp [W, boundary, Matrix.updateCol_ne hja, Matrix.updateCol_ne hj0]]
      exact nonneg_M p hσ j

private lemma count_step {d : ℕ} {p : Fin (d + 1) → ℕ} (hp : Monotone p)
    (hp0 : ¬ ∀ i, p i = 0) :
    ct (V * (M p).det) =
      ∑ j, ∑ r ∈ Ico (lower p j) (p j), ct (V * (M (Function.update p j r)).det) := by
  classical
  let C := ∑ j, ∑ r ∈ Ico (lower p j) (p j), (M (Function.update p j r)).det
  have h := det_shift (M p)
  simp_rw [det_step_col hp] at h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have hsum : ∑ j : Fin (d + 1), (if j = 0 ∧ p j = 0 then (boundary p).det else 0) =
      if p 0 = 0 then (boundary p).det else 0 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [hsum] at h
  change S (d + 1) * C + _ = S (d + 1) * (M p).det at h
  have hC : ct (V * C) =
      ∑ j, ∑ r ∈ Ico (lower p j) (p j), ct (V * (M (Function.update p j r)).det) := by
    simp [C, Finset.mul_sum, map_sum]
  rw [← hC]
  by_cases h0 : p 0 = 0
  · obtain ⟨a, ha⟩ := not_forall.mp hp0
    have ha0 : a ≠ 0 := by rintro rfl; exact ha h0
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ha
    obtain ⟨B, hB, hct⟩ := boundary_factor ha0 m hm
    rw [if_pos h0, hB, ← mul_add] at h
    rw [← mul_left_cancel₀ (S_ne d) h, mul_add, map_add, hct, add_zero]
  · rw [if_neg h0, add_zero] at h
    rw [mul_left_cancel₀ (S_ne d) h]

private def exponent {k : ℕ} (σ : Equiv.Perm (Fin k)) : Fin k → ℤ :=
  fun i => (σ i).val

private lemma sum_e {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    ∑ i, (σ i).val • e i = exponent σ := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [e, exponent]
  · intro i _ hi
    simp [e, hi]
  · simp

private lemma prod_X_pow {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    ∏ i, X i ^ (σ i).val = (AddMonoidAlgebra.single (exponent σ) 1 : L k) := by
  simp only [X, AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.prod_single,
    Finset.prod_const_one, sum_e]

private lemma prod_Y_pow {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    ∏ i, Y i ^ (σ i).val = (AddMonoidAlgebra.single (-exponent σ) 1 : L k) := by
  simp only [Y, AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.prod_single,
    Finset.prod_const_one, smul_neg, Finset.sum_neg_distrib, sum_e]

private lemma ct_pair {k : ℕ} (σ τ : Equiv.Perm (Fin k)) :
    ct (((↑(↑(Equiv.Perm.sign σ) : ℤ) : L k) * ∏ i, X i ^ (σ i).val) *
      ((↑(↑(Equiv.Perm.sign τ) : ℤ) : L k) * ∏ i, Y i ^ (τ i).val)) =
      if σ = τ then 1 else 0 := by
  classical
  rw [prod_X_pow, prod_Y_pow]
  by_cases h : σ = τ
  · subst τ
    rw [mul_mul_mul_comm, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    simp [ct, AddMonoidAlgebra.one_def]
  · have hh : exponent σ + -exponent τ ≠ 0 := by
      intro he
      apply h
      apply Equiv.ext
      intro i
      apply Fin.ext
      have hi := congrFun he i
      change ((σ i).val : ℤ) + -((τ i).val : ℤ) = 0 at hi
      omega
    rw [mul_mul_mul_comm, AddMonoidAlgebra.single_mul_single, mul_one, if_neg h,
      ← Int.cast_mul, AddMonoidAlgebra.intCast_def, AddMonoidAlgebra.single_mul_single, zero_add]
    simp [ct, hh]

private lemma count_zero (k : ℕ) :
    ct (V * (M (fun _ : Fin k => 0)).det) = (k.factorial : ℂ) := by
  classical
  have hm : M (fun _ : Fin k => 0) = Matrix.vandermonde Y := by
    apply Matrix.ext
    simp [M, u]
  rw [V, hm, ← Matrix.det_transpose (Matrix.vandermonde X),
    ← Matrix.det_transpose (Matrix.vandermonde Y), Matrix.det_apply', Matrix.det_apply']
  simp_rw [Matrix.transpose_apply, Matrix.vandermonde_apply, Finset.sum_mul, Finset.mul_sum,
    map_sum, ct_pair]
  simp [Fintype.card_perm]

private lemma sum_update_lt {k : ℕ} (p : Fin k → ℕ) {j : Fin k} {r : ℕ} (hr : r < p j) :
    (∑ i, Function.update p j r i) < ∑ i, p i := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ _),
    ← Finset.sum_erase_add univ p (Finset.mem_univ j)]
  simp only [Finset.sdiff_singleton_eq_erase]
  omega

private lemma count_paths {d : ℕ} (f : ℕ) (p : Fin (d + 1) → ℕ) (hp : Monotone p)
    (hf : ∑ i, p i ≤ f) :
    ct (V * (M p).det) = ((d + 1).factorial : ℂ) * (pathsAux (d + 1) f p : ℂ) := by
  classical
  induction f generalizing p with
  | zero =>
    have hp0 (i : Fin (d + 1)) : p i = 0 := by
      have hi : p i ≤ ∑ j, p j := Finset.single_le_sum (fun j _ => Nat.zero_le (p j))
        (Finset.mem_univ i)
      omega
    have h : p = fun _ => 0 := funext hp0
    rw [h, count_zero]
    simp [pathsAux]
  | succ f ih =>
    by_cases hp0 : ∀ i, p i = 0
    · have h : p = fun _ => 0 := funext hp0
      rw [h, count_zero]
      simp [pathsAux]
    · rw [count_step hp hp0, pathsAux, if_neg hp0]
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      have hsub : Finset.Ico (lower p j) (p j) ⊆ range (p j) := by
        intro r hr
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro r hr
        have hr' := Finset.mem_Ico.mp hr
        have hmono := (admissible hp hr'.2).mpr hr'.1
        rw [ih _ hmono (by have := sum_update_lt p hr'.2; omega)]
        rw [if_pos (show ∀ a b : Fin (d + 1), a ≤ b →
          Function.update p j r a ≤ Function.update p j r b from hmono)]
      · intro r hr hnot
        have hnot' : ¬ Monotone (Function.update p j r) := by
          intro h
          exact hnot (Finset.mem_Ico.mpr
            ⟨(admissible hp (Finset.mem_range.mp hr)).mp h, Finset.mem_range.mp hr⟩)
        simp [show ¬ (∀ a b : Fin (d + 1), a ≤ b →
          Function.update p j r a ≤ Function.update p j r b) from hnot']

private lemma count_rectangle (d n : ℕ) :
    ct (V * (M (fun _ : Fin (d + 1) => n)).det) = ((d + 1).factorial : ℂ) * (A n (d + 1) : ℂ) :=
  count_paths _ _ (fun _ _ _ => le_rfl) (by simp)

private def degree {k : ℕ} (a : Fin k → ℤ) : ℤ := ∑ i, a i

private def Homogeneous {k : ℕ} (m : ℤ) (f : L k) :=
  Supported (fun a => degree a = m) f

private lemma degree_add {k : ℕ} (a b : Fin k → ℤ) :
    degree (a + b) = degree a + degree b := Finset.sum_add_distrib

private lemma degree_zero (k : ℕ) : degree (0 : Fin k → ℤ) = 0 := by simp [degree]

private lemma degree_e {k : ℕ} (i : Fin k) : degree (e i) = 1 := by
  classical
  unfold degree
  rw [Finset.sum_eq_single i]
  · simp [e]
  · intro j _ hj
    simp [e, hj.symm]
  · simp

private lemma Homogeneous.mul {k : ℕ} {a b : ℤ} {f g : L k}
    (hf : Homogeneous a f) (hg : Homogeneous b g) : Homogeneous (a + b) (f * g) :=
  Supported.mul hf hg (by intro x y hx hy; exact (degree_add x y).trans (congrArg₂ (· + ·) hx hy))

private lemma homogeneous_prod {k : ℕ} {α : Type*} (s : Finset α)
    (w : α → ℤ) (f : α → L k) (h : ∀ i ∈ s, Homogeneous (w i) (f i)) :
    Homogeneous (∑ i ∈ s, w i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact supported_one (degree_zero k)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

private lemma Homogeneous.pow {k : ℕ} {a : ℤ} {f : L k}
    (hf : Homogeneous a f) (n : ℕ) : Homogeneous ((n : ℤ) * a) (f ^ n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    exact supported_one (degree_zero k)
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using ih.mul hf

private lemma homogeneous_X {k : ℕ} (i : Fin k) : Homogeneous 1 (X i) :=
  supported_single (degree_e i) 1

private lemma homogeneous_Y {k : ℕ} (i : Fin k) : Homogeneous (-1) (Y i) :=
  supported_single (by
    change (∑ j, -(e i j)) = -1
    rw [Finset.sum_neg_distrib]
    exact congrArg Neg.neg (degree_e i)) 1

private lemma homogeneous_S (k : ℕ) : Homogeneous 1 (S k) :=
  supported_sum _ _ (fun i _ => homogeneous_X i)

private lemma homogeneous_SY {k : ℕ} (i : Fin k) : Homogeneous 0 (S k * Y i) := by
  simpa only [add_neg_cancel] using (homogeneous_S k).mul (homogeneous_Y i)

private lemma homogeneous_u {k : ℕ} (i : Fin k) (n : ℕ) : Homogeneous 0 (u i n) := by
  cases n with
  | zero => exact supported_one (degree_zero k)
  | succ n =>
    have ht : Homogeneous 0 (t i) :=
      Supported.add (supported_one (degree_zero k)) (homogeneous_SY i)
    simpa only [mul_zero, add_zero, u] using (homogeneous_SY i).mul (ht.pow n)

private lemma homogeneous_det {k : ℕ} (F : Matrix (Fin k) (Fin k) (L k)) (w : Fin k → ℤ)
    (h : ∀ i j, Homogeneous (w j) (F i j)) : Homogeneous (∑ j, w j) F.det := by
  rw [Matrix.det_apply']
  refine supported_sum _ _ fun σ _ => ?_
  have hsign : Homogeneous 0 (↑(↑(Equiv.Perm.sign σ) : ℤ) : L k) := by
    rw [AddMonoidAlgebra.intCast_def]
    exact supported_single (degree_zero k) _
  change Homogeneous (∑ j, w j) _
  simpa only [zero_add] using hsign.mul (homogeneous_prod univ w _ (fun j _ => h (σ j) j))

private lemma homogeneous_VM {k : ℕ} (p : Fin k → ℕ) :
    Homogeneous 0 (V * (M p).det) := by
  have hv : Homogeneous (∑ j : Fin k, (j.val : ℤ)) V :=
    homogeneous_det _ _ (fun i j => by simpa [Matrix.vandermonde_apply] using (homogeneous_X i).pow j.val)
  have hm : Homogeneous (∑ j : Fin k, -(j.val : ℤ)) (M p).det :=
    homogeneous_det _ _ (fun i j => by simpa [M] using ((homogeneous_Y i).pow j.val).mul (homogeneous_u i (p j)))
  simpa only [Finset.sum_neg_distrib, add_neg_cancel] using hv.mul hm

private def angle {d : ℕ} (x : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cases 0 x

private def z {d : ℕ} (x : Fin d → ℝ) (i : Fin (d + 1)) : ℂ :=
  Complex.exp (Complex.I * angle x i)

private def box (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ => Set.Icc (-Real.pi) Real.pi

private lemma compact_box (d : ℕ) : IsCompact (box d) :=
  isCompact_univ_pi fun _ => isCompact_Icc

private def wave (m : ℤ) (y : ℝ) : ℂ :=
  Complex.exp ((m : ℂ) * Complex.I * (y : ℂ))

private def character {d : ℕ} (x : Fin d → ℝ) : Multiplicative (Fin (d + 1) → ℤ) →* ℂ where
  toFun a := ∏ i, wave (a.toAdd i) (angle x i)
  map_one' := by simp [wave]
  map_mul' a b := by
    simp [wave, Int.cast_add, add_mul, Complex.exp_add, Finset.prod_mul_distrib]

private def ev {d : ℕ} (x : Fin d → ℝ) : L (d + 1) →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ _ (character x)

private lemma ev_single {d : ℕ} (x : Fin d → ℝ) (a : Fin (d + 1) → ℤ) (c : ℂ) :
    ev x (AddMonoidAlgebra.single a c) = c * ∏ i, wave (a i) (angle x i) := by
  rw [ev, AddMonoidAlgebra.lift_single]
  rfl

private lemma ev_X {d : ℕ} (x : Fin d → ℝ) (i : Fin (d + 1)) : ev x (X i) = z x i := by
  rw [X, ev_single, one_mul, Finset.prod_eq_single i]
  · simp [e, wave, z]
  · intro j _ hj
    simp [e, hj.symm, wave]
  · simp

private lemma z_ne {d : ℕ} (x : Fin d → ℝ) (i : Fin (d + 1)) : z x i ≠ 0 :=
  Complex.exp_ne_zero _

private lemma ev_Y {d : ℕ} (x : Fin d → ℝ) (i : Fin (d + 1)) : ev x (Y i) = (z x i)⁻¹ := by
  have h := congrArg (ev x) (XY i)
  simp only [map_mul, map_one, ev_X] at h
  exact eq_inv_of_mul_eq_one_right h

private lemma ev_decompose {d : ℕ} (f : L (d + 1)) (x : Fin d → ℝ) :
    ev x f = ∑ a ∈ f.coeff.support, f.coeff a * ∏ i, wave (a i) (angle x i) := by
  have he := congrArg (ev x) (AddMonoidAlgebra.sum_coeff_single f)
  simpa only [Finsupp.sum, map_sum, ev_single] using he.symm

private lemma continuous_wave (m : ℤ) : Continuous (wave m) := by
  unfold wave
  fun_prop

private lemma continuous_angle {d : ℕ} (i : Fin (d + 1)) :
    Continuous (fun x : Fin d → ℝ => angle x i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_const
  · exact continuous_apply j

private lemma continuous_ev {d : ℕ} (f : L (d + 1)) : Continuous (fun x => ev x f) := by
  simp_rw [ev_decompose f]
  apply continuous_finsetSum
  intro a _
  exact continuous_const.mul (continuous_finsetProd _ fun i _ =>
    (continuous_wave (a i)).comp (continuous_angle i))

private lemma wave_integral (m : ℤ) :
    (∫ y in Set.Icc (-Real.pi) Real.pi, wave m y) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases hm : m = 0
  · subst m
    simp [wave, intervalIntegral.integral_const, two_mul]
  · simp only [wave]
    rw [integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero), if_neg hm]
    have he : Complex.exp ((m : ℂ) * Complex.I * Real.pi) =
        Complex.exp ((m : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
      calc
        _ = Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I) +
                  (m : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
          push_cast
          congr 1
          ring
        _ = _ := by rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    rw [he, sub_self, zero_div]

private lemma wave_prod_integral {d : ℕ} {a : Fin (d + 1) → ℤ} (ha : degree a = 0) :
    (∫ x in box d, ∏ i, wave (a i) (angle x i)) =
      if a = 0 then (2 * Real.pi : ℂ) ^ d else 0 := by
  classical
  simp only [Fin.prod_univ_succ, angle, Fin.cases_zero, Fin.cases_succ, wave, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, one_mul]
  change (∫ x in box d, ∏ i : Fin d, wave (a i.succ) (x i)) = _
  rw [box, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
  simp_rw [wave_integral]
  by_cases h : a = 0
  · simp [h]
  · have hi : ∃ i : Fin d, a i.succ ≠ 0 := by
      by_contra! h0
      apply h
      have hfirst : a 0 = 0 := by
        simpa [degree, Fin.sum_univ_succ, h0] using ha
      funext i
      exact Fin.cases hfirst h0 i
    obtain ⟨i, hi⟩ := hi
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Restricting one angle to zero keeps the constant coefficient of a
degree-zero Laurent polynomial. -/
private lemma integral_ev {d : ℕ} {f : L (d + 1)} (hf : Homogeneous 0 f) :
    (∫ x in box d, ev x f) = (2 * Real.pi : ℂ)^d * ct f := by
  classical
  simp_rw [ev_decompose f]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    have hterm (a) (ha : a ∈ f.coeff.support) :
        (∫ x in box d, ∏ i, wave (a i) (angle x i)) =
          if a = 0 then (2 * Real.pi : ℂ)^d else 0 :=
      wave_prod_integral (hf a ha)
    calc
      _ = ∑ a ∈ f.coeff.support, if a = 0 then f.coeff a * (2 * Real.pi : ℂ)^d else 0 := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [hterm a ha]
        split <;> simp
      _ = _ := by
        rw [Finset.sum_eq_single 0]
        · simp [ct, mul_comm]
        · intro a _ ha; simp [ha]
        · intro h
          have h0 := Finsupp.notMem_support_iff.mp h
          simp [h0]
  · intro a _
    exact (continuous_const.mul (continuous_finsetProd _ (fun i _ =>
      (continuous_wave (a i)).comp (continuous_angle i)))).continuousOn.integrableOn_compact (compact_box d)

private def weight {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ univ.erase i, ‖z x i - z x j‖

private def sumz {d : ℕ} (x : Fin d → ℝ) : ℂ := ∑ i, z x i

private def phase {d : ℕ} (x : Fin d → ℝ) : ℂ := ∏ i, z x i

private def B {d : ℕ} (x : Fin d → ℝ) : ℂ := (sumz x / (d + 1 : ℂ)) ^ (d + 1) / phase x

private def Q {d : ℕ} (x : Fin d → ℝ) : ℂ :=
  (∏ i, (sumz x + z x i) / (d + 2 : ℂ)) / phase x

private def scale (d m : ℕ) : ℝ :=
  ((d + 1 : ℝ) * (d + 2 : ℝ)^m)^(d + 1)

private lemma norm_vandermonde {k : ℕ} (v : Fin k → ℂ) :
    ‖(Matrix.vandermonde v).det‖ ^ 2 = ∏ i, ∏ j ∈ univ.erase i, ‖v i - v j‖ := by
  classical
  have hu (i : Fin k) : univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi, ne_iff_lt_or_gt]
  have hd (i : Fin k) : Disjoint (Finset.Iio i) (Finset.Ioi i) := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    exact (Finset.mem_Iio.mp hj).not_gt (Finset.mem_Ioi.mp hj')
  have hlo (i : Fin k) : Finset.Iio i = univ.filter (· < i) := by ext; simp
  have hhi (i : Fin k) : Finset.Ioi i = univ.filter (i < ·) := by ext; simp
  have hswap : (∏ i, ∏ j ∈ Finset.Iio i, ‖v i - v j‖) =
      ∏ i, ∏ j ∈ Finset.Ioi i, ‖v j - v i‖ := by
    simp only [hlo, hhi, Finset.prod_filter]
    exact Finset.prod_comm
  simp only [Matrix.det_vandermonde, norm_prod, hu, Finset.prod_union (hd _),
    Finset.prod_mul_distrib, hswap, pow_two]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact Finset.prod_congr rfl fun j _ => norm_sub_rev _ _

private lemma vandermonde_circle {d : ℕ} (x : Fin d → ℝ) :
    (Matrix.vandermonde (z x)).det *
      (Matrix.vandermonde (fun i => (z x i)⁻¹)).det = (weight x : ℂ) := by
  have hn (i : Fin (d + 1)) : ‖z x i‖ = 1 := by
    unfold z
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  have hs (i : Fin (d + 1)) : (z x i)⁻¹ = (starRingEnd ℂ) (z x i) := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn i]
    simp
  have hv : Matrix.vandermonde (fun i => (z x i)⁻¹) =
      (starRingEnd ℂ).mapMatrix (Matrix.vandermonde (z x)) := by
    apply Matrix.ext
    intro i j
    simp [Matrix.vandermonde_apply, hs]
  rw [hv, ← RingHom.map_det, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_vandermonde, weight]

private lemma ev_V {d : ℕ} (x : Fin d → ℝ) :
    ev x (V : L (d + 1)) = (Matrix.vandermonde (z x)).det := by
  rw [V, AlgHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  simp [Matrix.vandermonde_apply, ev_X]

private lemma ev_M {d : ℕ} (x : Fin d → ℝ) (n : ℕ) :
    ev x (M (fun _ : Fin (d + 1) => n)).det =
      (∏ i, ev x (u i n)) * (Matrix.vandermonde (fun i => (z x i)⁻¹)).det := by
  rw [AlgHom.map_det, ← Matrix.det_mul_column]
  congr 1
  apply Matrix.ext
  intro i j
  simp [M, Matrix.vandermonde_apply, ev_Y, mul_comm]

private lemma ev_u {d : ℕ} (x : Fin d → ℝ) (i : Fin (d + 1)) (m : ℕ) :
    ev x (u i (m + 1)) =
      ((d + 1 : ℂ) * (d + 2 : ℂ)^m) *
        (sumz x / (d + 1 : ℂ) / z x i *
          (((sumz x + z x i) / (d + 2 : ℂ)) / z x i)^m) := by
  have h1 : (d + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have h2 : (d + 2 : ℂ) ≠ 0 := by exact_mod_cast (by omega : d + 2 ≠ 0)
  have heS : ev x (S (d + 1)) = sumz x := by simp [S, sumz, ev_X]
  have ht : ev x (t i) = (sumz x + z x i) / z x i := by
    simp only [t, map_add, map_one, map_mul, heS, ev_Y]
    rw [add_div, div_self (z_ne x i), div_eq_mul_inv, add_comm]
  rw [u, map_mul, map_mul, map_pow, ht, heS, ev_Y]
  have split (a c : ℂ) (hc : c ≠ 0) : c * (a / c / z x i) = a / z x i := by
    field_simp [hc, z_ne x i]
  rw [← div_eq_mul_inv, ← split (sumz x) _ h1, ← split (sumz x + z x i) _ h2, mul_pow]
  ring

private lemma ev_rectangle {d : ℕ} (x : Fin d → ℝ) (m : ℕ) :
    ev x (V * (M (fun _ : Fin (d + 1) => m + 1)).det) =
      (weight x : ℂ) * (B x * Q x ^ m) * (scale d m : ℂ) := by
  have hu : (∏ i, ev x (u i (m + 1))) = (scale d m : ℂ) * (B x * Q x ^ m) := by
    simp only [ev_u, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow, Finset.prod_div_distrib, B, Q, phase, scale,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one, Complex.ofReal_ofNat, mul_pow]
  rw [map_mul, ev_V, ev_M, hu]
  rw [show ∀ a b c e : ℂ, a * ((b * c) * e) = (a * e) * c * b by intros; ring,
    vandermonde_circle]

private lemma box_eq (d : ℕ) : box d = {x | ∀ i, |x i| ≤ Real.pi} := by
  ext x
  change (∀ i ∈ (Set.univ : Set (Fin d)), x i ∈ Set.Icc (-Real.pi) Real.pi) ↔ _
  simp only [Set.mem_univ, true_implies, Set.mem_Icc, Set.mem_ofPred_eq, abs_le]

private lemma unnormalized (d m : ℕ) :
    (2 * Real.pi)^d * ((d + 1).factorial : ℝ) * (A (m + 1) (d + 1) : ℝ) =
      scale d m * ∫ x in box d, weight x * (B x * Q x ^ m).re := by
  let f : L (d + 1) := V * (M (fun _ : Fin (d + 1) => m + 1)).det
  have hf : IntegrableOn (fun x => ev x f) (box d) :=
    (continuous_ev f).continuousOn.integrableOn_compact (compact_box d)
  have h := integral_ev (homogeneous_VM (fun _ : Fin (d + 1) => m + 1))
  rw [count_rectangle d (m + 1)] at h
  have hre := congrArg Complex.re h
  change (∫ x in box d, ev x f).re = _ at hre
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_assoc] at hre
  have hpoint (x : Fin d → ℝ) : (ev x f).re =
      scale d m * (weight x * (B x * Q x ^ m).re) := by
    rw [show ev x f = _ from ev_rectangle x m]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
    ring
  calc
    _ = (∫ x in box d, ev x f).re := hre.symm
    _ = ∫ x in box d, (ev x f).re := by
      simpa only [RCLike.re_eq_complex_re] using (integral_re hf).symm
    _ = _ := by simp_rw [hpoint, integral_const_mul]

private theorem h1 : OMA.R_oeis_a227578_R1.H1 := by
  classical
  unfold OMA.R_oeis_a227578_R1.H1
  dsimp only
  intro d n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change (A (m + 1) (d + 1) : ℝ) / (d + 2 : ℝ)^((d + 1) * (m + 1)) =
    ((d + 1 : ℝ) / (d + 2 : ℝ))^(d + 1) /
      (((d + 1).factorial : ℝ) * (2 * Real.pi)^d) *
      ∫ x : Fin d → ℝ, {x | ∀ i, |x i| ≤ Real.pi}.indicator
        (fun y => weight y * (B y * Q y ^ m).re) x
  rw [← box_eq, integral_indicator (compact_box d).measurableSet]
  have h := unnormalized d m
  have hk : (0 : ℝ) < ((d + 1).factorial : ℝ) := by positivity
  have hh : (0 : ℝ) < (2 * Real.pi)^d := by positivity
  have hq : (0 : ℝ) < (d + 2 : ℝ) := by positivity
  have hA : (A (m + 1) (d + 1) : ℝ) =
      (scale d m * ∫ x in box d, weight x * (B x * Q x ^ m).re) /
        ((2 * Real.pi)^d * ((d + 1).factorial : ℝ)) :=
    (eq_div_iff (mul_ne_zero hh.ne' hk.ne')).mpr (by rwa [mul_comm])
  have hs : scale d m = (d + 1 : ℝ)^(d + 1) * (d + 2 : ℝ)^((d + 1)*m) := by
    unfold scale
    rw [mul_pow (d + 1 : ℝ), ← pow_mul, Nat.mul_comm m]
  rw [hA, hs, Nat.mul_succ, pow_add, div_pow]
  field_simp [hh.ne', hk.ne', hq.ne']
  ring

end

end A227578

theorem oeis_a227578_case1Proof : OMA.R_oeis_a227578_R1.H1 :=
  A227578.h1

end OMACombCase1


namespace OMACombCase2


-- Step oeis-a227578.R1.H2
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

open Filter Finset Complex
open scoped Topology

private theorem exp_quadratic (a : ℂ) :
    Tendsto (fun z : ℂ => (exp (z * a) - (1 + z * a)) / z ^ 2)
      (𝓝[≠] 0) (𝓝 (a ^ 2 / 2)) := by
  by_cases ha : a = 0
  · simp [ha]
  have ht := (Complex.exp_sub_sum_range_succ_isLittleO_pow 2).tendsto_div_nhds_zero
  have hz : Tendsto (fun z : ℂ => z * a) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      (show Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const a
  have h := ((ht.comp hz).mul_const (a ^ 2)).add_const (a ^ 2 / 2)
  simp only [zero_mul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hne
  change z ≠ 0 at hne
  dsimp [Function.comp_def]
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  field_simp
  ring

/-- After centering the frequencies, the linear terms in the average cancel. -/
private theorem centered_average {m : ℕ} (u : Fin m → ℂ) (hm : (m : ℂ) ≠ 0)
    (hu : ∑ j, u j = 0) :
    Tendsto (fun z : ℂ => ((∑ j, exp (z * u j)) / m - 1) / z ^ 2)
      (𝓝[≠] 0) (𝓝 ((∑ j, (u j) ^ 2) / (2 * m))) := by
  have h := (tendsto_finsetSum univ (fun j _ => exp_quadratic (u j))).div_const (m : ℂ)
  rw [← sum_div, div_div] at h
  refine h.congr fun z => ?_
  rw [← sum_div, sum_sub_distrib, sum_add_distrib, ← mul_sum, hu]
  simp [field]

/-- At quadratic order the coefficients of a product of centered factors add. -/
private theorem centered_product {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℂ)
    (hF : ∀ i ∈ s, Tendsto (F i) (𝓝[≠] 0) (𝓝 1))
    (hc : ∀ i ∈ s, Tendsto (fun z : ℂ => (F i z - 1) / z ^ 2) (𝓝[≠] 0) (𝓝 (c i))) :
    Tendsto (fun z : ℂ => ((∏ i ∈ s, F i z) - 1) / z ^ 2) (𝓝[≠] 0) (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    have h := (hc i (mem_insert_self ..)).add ((hF i (mem_insert_self ..)).mul
      (ih (fun j hj => hF j (mem_insert_of_mem hj)) (fun j hj => hc j (mem_insert_of_mem hj))))
    rw [one_mul] at h
    refine h.congr fun z => ?_
    rw [prod_insert hi]
    ring

private theorem sum_sq_shift {p : ℕ} (b : Fin p → ℂ) (hb : ∑ j, b j = 0) (t : ℂ) :
    (∑ j, (b j - t) ^ 2) = (∑ j, b j ^ 2) + p * t ^ 2 := by
  have expand (x : ℂ) : (x - t) ^ 2 = x ^ 2 + x * (-2 * t) + t ^ 2 := by ring
  simp [expand, sum_add_distrib, ← sum_mul, hb]

/-- Center each factor at its own mean. The centering phases multiply to the original
denominator, and summing the quadratic terms leaves the variance of the original frequencies. -/
private theorem fourier_limit {p : ℕ} (a : Fin p → ℂ) (μ : ℂ) (hμ : ∑ i, (a i - μ) = 0) :
    Tendsto (fun z : ℂ =>
      (((∏ i, ((∑ j, exp (z * a j)) + exp (z * a i)) / (p + 1)) /
        (∏ i, exp (z * a i))) - 1) / z ^ 2) (𝓝[≠] 0)
      (𝓝 ((p : ℂ) * (p + 2) / (p + 1) ^ 2 * (∑ i, (a i - μ) ^ 2) / 2)) := by
  let b (i : Fin p) := a i - μ
  let c (i : Fin p) := b i / (p + 1)
  let u (i : Fin p) : Fin (p+1) → ℂ := Fin.cases (b i - c i) (fun j => b j - c i)
  let F (i : Fin p) (z : ℂ) := (∑ j, exp (z * u i j)) / (p + 1)
  let B := ∑ j, b j ^ 2
  have hd : (p : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
  have hb : ∑ i, b i = 0 := hμ
  have hu (i : Fin p) : ∑ j, u i j = 0 := by
    rw [Fin.sum_univ_succ]
    change b i - c i + (∑ j, (b j - c i)) = 0
    rw [sum_sub_distrib, hb]
    simp [c, field]
  have hF (i : Fin p) : Tendsto (F i) (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous (F i) := by dsimp [F]; fun_prop
    have hz : F i 0 = 1 := by simp [F, hd]
    rw [← hz]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have coeff (i : Fin p) : (∑ j, u i j ^ 2) / (2 * (p + 1)) =
      B / (2 * (p + 1)) + b i ^ 2 * ((p : ℂ) / (2 * (p + 1) ^ 2)) := by
    rw [Fin.sum_univ_succ]
    change ((b i - c i) ^ 2 + (∑ j, (b j - c i) ^ 2)) / _ = _
    rw [sum_sq_shift b hb]
    dsimp [B, c]
    field_simp
    ring
  have hc (i : Fin p) : Tendsto (fun z : ℂ => (F i z - 1) / z ^ 2) (𝓝[≠] 0)
      (𝓝 (B / (2 * (p + 1)) + b i ^ 2 * ((p : ℂ) / (2 * (p + 1) ^ 2)))) := by
    rw [← coeff]
    simpa only [Nat.cast_add, Nat.cast_one, F] using
      centered_average (u i) (by exact_mod_cast Nat.succ_ne_zero p) (hu i)
  have h := centered_product univ F _ (fun i _ => hF i) (fun i _ => hc i)
  have hsum : (∑ i : Fin p, (B / (2 * (p + 1)) + b i ^ 2 * ((p : ℂ) / (2 * (p + 1) ^ 2)))) =
      (p : ℂ) * (p + 2) / (p + 1) ^ 2 * B / 2 := by
    rw [sum_add_distrib, ← sum_mul]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    change _ + B * _ = _
    field_simp
    ring
  rw [hsum] at h
  have shift (z : ℂ) (i j : Fin p) : exp (z * (b j - c i)) =
      exp (z * a j) / exp (z * (μ + c i)) := by
    rw [← exp_sub]
    congr 1
    dsimp [b]
    ring
  have factor (z : ℂ) (i : Fin p) : F i z =
      (((∑ j, exp (z * a j)) + exp (z * a i)) / (p + 1)) / exp (z * (μ + c i)) := by
    dsimp only [F]
    rw [Fin.sum_univ_succ]
    simp only [u, Fin.cases_zero, Fin.cases_succ, shift, ← sum_div]
    ring
  have phase (z : ℂ) : (∏ i, exp (z * (μ + c i))) = ∏ i, exp (z * a i) := by
    have hmean : ∑ i, a i = p * μ := by
      simpa only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        sub_eq_zero] using hμ
    have hz : ∑ i, c i = 0 := by simp only [c, ← sum_div, hb, zero_div]
    rw [← exp_sum, ← exp_sum, ← mul_sum, ← mul_sum, sum_add_distrib, hz, add_zero, hmean]
    simp
  refine h.congr fun z => ?_
  simp only [factor, prod_div_distrib, phase]

theorem oeis_a227578_case2Proof : OMA.R_oeis_a227578_R1.H2 := by
  intro d x
  let α : Fin (d + 1) → ℝ := Fin.cases 0 x
  let avg := (∑ i, α i) / ((d : ℝ) + 1)
  let a (i : Fin (d + 1)) := I * (α i : ℂ)
  let μ := I * (avg : ℂ)
  have hd : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have ha : ∑ i, (a i - μ) = 0 := by
    simp only [a, μ, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, avg]
    push_cast
    field_simp
    ring
  let t (n : ℕ) : ℂ := (((Real.sqrt n)⁻¹ : ℝ) : ℂ)
  have ht : Tendsto t atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa only [t, Function.comp_def, ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp h
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      change ((↑((Real.sqrt n)⁻¹) : ℂ)) ≠ 0
      exact_mod_cast (inv_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne')
  have h := (fourier_limit a μ ha).comp ht
  have hs (i : Fin (d + 1)) : (a i - μ) ^ 2 = -(((α i - avg) ^ 2 : ℝ) : ℂ) := by
    push_cast
    dsimp [a, μ]
    rw [← mul_sub, mul_pow, I_sq]
    ring
  have hcoeff : ((↑(d + 1 : ℕ) : ℂ) * (↑(d + 1 : ℕ) + 2) / (↑(d + 1 : ℕ) + 1) ^ 2 *
      (∑ i, (a i - μ) ^ 2) / 2) =
      ((-(((d:ℝ)+1)*(d+3)/(d+2)^2) * (∑ i, (α i - avg)^2) / 2 : ℝ) : ℂ) := by
    simp_rw [hs]
    push_cast
    rw [sum_neg_distrib]
    ring
  rw [hcoeff] at h
  let Z (n : ℕ) (i : Fin (d + 1)) :=
    exp (I * (Fin.cases (motive := fun _ => ℝ) 0 ((Real.sqrt n)⁻¹ • x) i : ℂ))
  have hz (n : ℕ) (i : Fin (d + 1)) : exp (t n * a i) = Z n i := by
    have e : Fin.cases (motive := fun _ => ℝ) 0 ((Real.sqrt n)⁻¹ • x) i =
        (Real.sqrt n)⁻¹ * α i := by
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [α, Pi.smul_apply]
    dsimp only [Z]
    rw [e, Complex.ofReal_mul]
    dsimp only [t, a]
    congr 1
    ring
  change Tendsto (fun n : ℕ => (n : ℂ) *
    (((∏ i, ((∑ j, Z n j) + Z n i) / (d + 2)) / ∏ i, Z n i) - 1)) atTop _
  refine h.congr fun n => ?_
  have ht2 : t n ^ 2 = (n : ℂ)⁻¹ := by
    dsimp only [t]
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by positivity), Complex.ofReal_inv,
      Complex.ofReal_natCast]
  dsimp only [Function.comp_def]
  simp only [hz, ht2, div_inv_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [show (d : ℂ) + 1 + 1 = d + 2 by ring, mul_comm]

end OMACombCase2


namespace OMACombCase3


/-! Pairing each extra phase with the phase at angle zero gives Gaussian decay in its
coordinate. After dilation, each Vandermonde chord is bounded by the corresponding angle
difference, so a product of one-dimensional polynomial Gaussians dominates the integrand. -/

open MeasureTheory Filter Finset
open scoped BigOperators

private noncomputable def unitPhase (t : ℝ) : ℂ := Complex.exp (Complex.I * t)

@[simp] private lemma norm_unitPhase (t : ℝ) : ‖unitPhase t‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal t

private lemma chord_le (u v : ℝ) : ‖unitPhase u - unitPhase v‖ ≤ |u - v| := by
  have h : unitPhase u - unitPhase v = unitPhase v * (unitPhase (u - v) - 1) := by
    rw [mul_sub, mul_one, sub_left_inj]
    unfold unitPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h, norm_mul, norm_unitPhase, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private lemma one_add_phase_le (t : ℝ) (ht : |t| ≤ Real.pi) :
    ‖1 + unitPhase t‖ ≤ 2 - t ^ 2 / Real.pi ^ 2 := by
  have ht' : |t / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right ht (by norm_num)
  have hcos : 0 ≤ Real.cos (t / 2) :=
    Real.cos_nonneg_of_mem_Icc (abs_le.mp ht')
  have hexp : 1 + unitPhase t = unitPhase (t / 2) * ((2 * Real.cos (t / 2) : ℝ) : ℂ) := by
    unfold unitPhase
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.two_cos,
      mul_add, ← Complex.exp_add, ← Complex.exp_add]
    have hp : Complex.I * ((t / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I =
        Complex.I * (t : ℂ) := by push_cast; ring
    have hm : Complex.I * ((t / 2 : ℝ) : ℂ) + -((t / 2 : ℝ) : ℂ) * Complex.I = 0 := by ring
    rw [hp, hm, Complex.exp_zero, add_comm]
  rw [hexp, norm_mul, norm_unitPhase, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by norm_num) hcos)]
  have hb := Real.cos_le_one_sub_mul_cos_sq (ht'.trans (by linarith [Real.pi_pos]))
  calc
    2 * Real.cos (t / 2) ≤ 2 * (1 - 2 / Real.pi ^ 2 * (t / 2) ^ 2) := by gcongr
    _ = _ := by ring

private lemma integrable_factor {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Integrable (fun t : ℝ => (1 + t ^ (2 * m)) * Real.exp (-c * t ^ 2)) := by
  have hp : Integrable (fun t : ℝ => t ^ (2 * m) * Real.exp (-c * t ^ 2)) := by
    simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hc
      ((neg_lt_zero.mpr zero_lt_one).trans_le (Nat.cast_nonneg (2 * m)))
  simp only [add_mul, one_mul]
  exact (integrable_exp_neg_mul_sq hc).add hp

private lemma max_abs_pow_le (t : ℝ) (m : ℕ) :
    max 1 |t| ^ m ≤ 1 + t ^ (2 * m) := by
  rw [pow_mul, ← sq_abs t, ← pow_mul, Nat.mul_comm 2 m, pow_mul]
  by_cases ht : |t| ≤ 1
  · rw [max_eq_left ht, one_pow]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [max_eq_right (le_of_not_ge ht)]
    nlinarith [sq_nonneg (|t| ^ m - 1 / 2)]

private lemma dilated_exp_pow {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    Real.exp (-c * ((Real.sqrt n)⁻¹ * t) ^ 2) ^ (n - 1) ≤
      Real.exp (-(c / 2) * t ^ 2) := by
  rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg n), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have hratio : (1 / 2 : ℝ) ≤ ((n : ℝ) - 1) / n := by
    apply (le_div_iff₀ hpos).2
    linarith
  have hm := mul_le_mul_of_nonneg_right hratio (mul_nonneg hc (sq_nonneg t))
  calc
    _ = -(((n : ℝ) - 1) / n * (c * t ^ 2)) := by ring
    _ ≤ _ := by linarith

set_option maxHeartbeats 1000000 in
theorem oeis_a227578_case3Proof : OMA.R_oeis_a227578_R1.H3 := by
  classical
  intro d
  let angle (x : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.cases 0 x
  let z (x : Fin d → ℝ) (i : Fin (d + 1)) : ℂ := unitPhase (angle x i)
  let sumz (x : Fin d → ℝ) : ℂ := ∑ i, z x i
  let phase (x : Fin d → ℝ) : ℂ := ∏ i, z x i
  let B (x : Fin d → ℝ) : ℂ := (sumz x / (d + 1 : ℂ)) ^ (d + 1) / phase x
  let Q (x : Fin d → ℝ) : ℂ := (∏ i, (sumz x + z x i) / (d + 2 : ℂ)) / phase x
  let weight (x : Fin d → ℝ) : ℝ := ∏ i, ∏ j ∈ univ.erase i, ‖z x i - z x j‖
  let domain : Set (Fin d → ℝ) := {x | ∀ i, |x i| ≤ Real.pi}
  let core (n : ℕ) (x : Fin d → ℝ) : ℝ :=
    domain.indicator (fun y => weight y * (B y * Q y ^ (n - 1)).re) x
  let m := (d + 1) * d
  let c : ℝ := 1 / (Real.pi ^ 2 * (d + 2))
  have hc : 0 < c := by dsimp [c]; positivity
  change ∃ G : (Fin d → ℝ) → ℝ, Integrable G ∧ ∀ᶠ n : ℕ in atTop,
    ∀ x, ‖(Real.sqrt n) ^ m * core n ((Real.sqrt n)⁻¹ • x)‖ ≤ G x

  have norm_z (y : Fin d → ℝ) (i : Fin (d + 1)) : ‖z y i‖ = 1 := norm_unitPhase _
  have norm_phase (y : Fin d → ℝ) : ‖phase y‖ = 1 := by
    simp [phase, norm_prod, norm_z]
  have B_le (y : Fin d → ℝ) : ‖B y‖ ≤ 1 := by
    have hs : ‖sumz y‖ ≤ (d : ℝ) + 1 := by
      simpa [sumz, norm_z] using norm_sum_le univ (z y)
    have hb : ‖sumz y / (d + 1 : ℂ)‖ ≤ 1 := by
      rw [norm_div, ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ,
        div_le_iff₀ (by positivity), one_mul]
      exact hs
    dsimp only [B]
    rw [norm_div, norm_phase, div_one, norm_pow]
    simpa using pow_le_pow_left₀ (norm_nonneg _) hb (d + 1)

  -- Each factor of Q pairs its extra phase with the phase at angle zero.
  have Q_le (y : Fin d → ℝ) (hy : y ∈ domain) :
      ‖Q y‖ ≤ ∏ j : Fin d, Real.exp (-c * (y j) ^ 2) := by
    have hsum : ‖∑ j : Fin d, z y j.succ‖ ≤ (d : ℝ) := by
      simpa [norm_z] using norm_sum_le univ (fun j : Fin d => z y j.succ)
    have hz0 : z y 0 = 1 := by simp [z, angle, unitPhase]
    have hfactor (i : Fin (d + 1)) :
        ‖(sumz y + z y i) / (d + 2 : ℂ)‖ ≤ Real.exp (-c * (angle y i) ^ 2) := by
      have ha : |angle y i| ≤ Real.pi := by
        refine Fin.cases ?_ (fun j => hy j) i
        simpa [angle] using Real.pi_pos.le
      have hsum' : sumz y + z y i = (1 + z y i) + ∑ j : Fin d, z y j.succ := by
        dsimp only [sumz]
        rw [Fin.sum_univ_succ, hz0]
        ac_rfl
      have hadd := (norm_add_le (1 + z y i) (∑ j : Fin d, z y j.succ)).trans
        (add_le_add (one_add_phase_le (angle y i) ha) hsum)
      rw [hsum', norm_div, show (d + 2 : ℂ) = ((d + 2 : ℕ) : ℂ) by push_cast; rfl,
        Complex.norm_natCast, Nat.cast_add, Nat.cast_ofNat]
      calc
        _ ≤ (2 - (angle y i) ^ 2 / Real.pi ^ 2 + d) / (d + 2) :=
          div_le_div_of_nonneg_right hadd (by positivity)
        _ = -c * (angle y i) ^ 2 + 1 := by
          dsimp [c]
          field_simp [Real.pi_pos.ne', show (d : ℝ) + 2 ≠ 0 by positivity]
          ring
        _ ≤ _ := Real.add_one_le_exp _
    dsimp only [Q]
    rw [norm_div, norm_phase, div_one, norm_prod]
    calc
      _ ≤ ∏ i : Fin (d + 1), Real.exp (-c * (angle y i) ^ 2) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hfactor i)
      _ = _ := by simp [Fin.prod_univ_succ, angle]

  let G (x : Fin d → ℝ) : ℝ :=
    (2 : ℝ) ^ m * ∏ j, (1 + (x j) ^ (2 * m)) * Real.exp (-(c / 2) * (x j) ^ 2)
  have poly_nonneg (t : ℝ) : 0 ≤ 1 + t ^ (2 * m) := by
    rw [pow_mul]
    positivity
  have G_nonneg (x : Fin d → ℝ) : 0 ≤ G x := by
    apply mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => ?_)
    exact mul_nonneg (poly_nonneg _) (Real.exp_pos _).le
  refine ⟨G, ?_, ?_⟩
  · have hprod : Integrable (fun x : Fin d → ℝ =>
        ∏ j, (1 + (x j) ^ (2 * m)) * Real.exp (-(c / 2) * (x j) ^ 2)) :=
      Integrable.fintype_prod (f := fun _ t => (1 + t ^ (2 * m)) * Real.exp (-(c / 2) * t ^ 2))
        (fun _ => integrable_factor (half_pos hc) m)
    exact hprod.const_mul _
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  intro x
  let r := Real.sqrt n
  let y := r⁻¹ • x
  have hr : 0 < r := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  change ‖r ^ m * core n y‖ ≤ G x
  by_cases hy : y ∈ domain
  · have hQ : ‖Q y‖ ^ (n - 1) ≤ ∏ j : Fin d, Real.exp (-(c / 2) * (x j) ^ 2) := by
      calc
        _ ≤ (∏ j : Fin d, Real.exp (-c * (y j) ^ 2)) ^ (n - 1) :=
          pow_le_pow_left₀ (norm_nonneg _) (Q_le y hy) _
        _ ≤ _ := by
          rw [← Finset.prod_pow]
          exact Finset.prod_le_prod (fun _ _ => by positivity)
            (fun j _ => dilated_exp_pow hc.le hn (x j))

    -- Distribute the dilation over all (d + 1) * d chord factors.
    let R : ℝ := ∏ j : Fin d, max 1 |x j|
    have hR : 1 ≤ R := Finset.one_le_prod (fun _ _ => le_max_left _ _)
    have habs (i : Fin (d + 1)) : |angle x i| ≤ R := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [angle] using zero_le_one.trans hR
      · apply (le_max_right 1 |x j|).trans
        dsimp only [R]
        rw [← Finset.prod_erase_mul univ (fun j => max 1 |x j|) (Finset.mem_univ j)]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (Finset.one_le_prod (fun _ _ => le_max_left _ _))
          (zero_le_one.trans (le_max_left 1 |x j|))
    have hangle (i : Fin (d + 1)) : angle y i = r⁻¹ * angle x i := by
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [y, angle, Pi.smul_apply]
    have hchord (i j : Fin (d + 1)) : r * ‖z y i - z y j‖ ≤ 2 * R := by
      calc
        _ ≤ r * |angle y i - angle y j| :=
          mul_le_mul_of_nonneg_left (chord_le _ _) hr.le
        _ = |angle x i - angle x j| := by
          rw [hangle, hangle, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hr),
            ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
        _ ≤ |angle x i| + |angle x j| := abs_sub _ _
        _ ≤ _ := by linarith [habs i, habs j]
    have hw : r ^ m * weight y ≤ (2 : ℝ) ^ m * ∏ j : Fin d, (1 + (x j) ^ (2 * m)) := by
      calc
        _ = ∏ i, ∏ j ∈ univ.erase i, r * ‖z y i - z y j‖ := by
          simp only [weight, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_erase_of_mem, Finset.mem_univ, card_univ, Fintype.card_fin,
            Nat.add_sub_cancel]
          rw [← pow_mul, Nat.mul_comm d (d + 1)]
        _ ≤ ∏ i : Fin (d + 1), ∏ _j ∈ univ.erase i, 2 * R :=
          Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
            (fun i _ => Finset.prod_le_prod (fun _ _ => by positivity) (fun j _ => hchord i j))
        _ = (2 * R) ^ m := by
          simp only [Finset.prod_const, Finset.card_erase_of_mem, Finset.mem_univ, card_univ,
            Fintype.card_fin, Nat.add_sub_cancel, ← pow_mul, m]
          rw [Nat.mul_comm d (d + 1)]
        _ ≤ _ := by
          rw [mul_pow, show R ^ m = ∏ j : Fin d, (max 1 |x j|) ^ m from
            (Finset.prod_pow _ _ _).symm]
          exact mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod (fun _ _ => by positivity) (fun j _ => max_abs_pow_le (x j) m))
            (by positivity)

    have hw0 : 0 ≤ weight y := Finset.prod_nonneg fun _ _ =>
      Finset.prod_nonneg fun _ _ => norm_nonneg _
    dsimp only [core]
    rw [Set.indicator_of_mem hy, norm_mul, norm_mul,
      Real.norm_of_nonneg (pow_nonneg hr.le _), Real.norm_of_nonneg hw0, ← mul_assoc]
    calc
      _ ≤ (r ^ m * weight y) * (‖B y‖ * ‖Q y‖ ^ (n - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg hr.le _) hw0)
        rw [← norm_pow, ← norm_mul]
        exact Complex.abs_re_le_norm _
      _ ≤ (r ^ m * weight y) * ‖Q y‖ ^ (n - 1) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg hr.le _) hw0)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (B_le y)
          (pow_nonneg (norm_nonneg _) _)
      _ ≤ ((2 : ℝ) ^ m * ∏ j : Fin d, (1 + (x j) ^ (2 * m))) *
          ∏ j : Fin d, Real.exp (-(c / 2) * (x j) ^ 2) :=
        mul_le_mul hw hQ (by positivity)
          (mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => poly_nonneg (x j)))
      _ = G x := by
        dsimp only [G]
        rw [Finset.prod_mul_distrib, mul_assoc]
  · simpa [core, Set.indicator_of_notMem hy] using G_nonneg x

end OMACombCase3


theorem OMA.solution : type_of% @OMA.S_oeis_a227578.main :=
  OMA.R_oeis_a227578_R1.main OMACombCase1.oeis_a227578_case1Proof OMACombCase2.oeis_a227578_case2Proof OMACombCase3.oeis_a227578_case3Proof
