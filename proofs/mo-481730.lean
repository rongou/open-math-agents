import OMAStatements.S_mo_481730
import Mathlib
-- Credit: @pankajarm

namespace OMA.X195w6C
open OMA.S_mo_481730 NormedSpace

theorem expadd {B : Type} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] {x y : B}
    (h : Commute x y) : exp (x + y) = exp x * exp y :=
  exp_add_of_commute_of_mem_ball (𝕂 := ℝ) h
    (by rw [expSeries_radius_eq_top]; exact edist_lt_top _ _)
    (by rw [expSeries_radius_eq_top]; exact edist_lt_top _ _)

theorem expcont {B : Type} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] :
    Continuous (exp : B → B) :=
  continuous_iff_continuousAt.2 fun x => (exp_analytic (𝕂 := ℝ) x).continuousAt

section P1
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem adCLM_apply (X y : A) : adCLM X y = X * y - y * X := rfl
theorem leftMulCLM_apply (a y : A) : leftMulCLM a y = a * y := rfl

theorem conj_eq (X H : A) (s : ℝ) :
    exp (s • (-X)) * H * exp (s • X) = exp ((-s) • adCLM X) H := by
  set T := adCLM X with hT
  let m : ℝ → A := fun u => exp (u • (-X)) * H * exp (u • X)
  have hm : ∀ u : ℝ, HasDerivAt m (-(T (m u))) u := by
    intro u
    have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-X) u
    have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X u
    have h := (h1.mul_const H).mul h2
    refine HasDerivAt.congr_deriv h ?_
    simp only [m, hT, adCLM_apply]; noncomm_ring
  let k : ℝ → A := fun u => exp (u • T) (m u)
  have hk : ∀ u, HasDerivAt k 0 u := by
    intro u
    have h3 := hasDerivAt_exp_smul_const (𝕂 := ℝ) T u
    have h := h3.clm_apply (hm u)
    refine HasDerivAt.congr_deriv h ?_
    show exp (u • T) (T (m u)) + exp (u • T) (-T (m u)) = 0
    rw [map_neg, add_neg_cancel]
  have hconst : k s = k 0 :=
    is_const_of_deriv_eq_zero (fun u => (hk u).differentiableAt) (fun u => (hk u).deriv) s 0
  have hk0 : k 0 = H := by
    show exp ((0 : ℝ) • T) (exp ((0 : ℝ) • (-X)) * H * exp ((0 : ℝ) • X)) = H
    have e0 : (0 : ℝ) • T = 0 := by ext; simp
    rw [e0, zero_smul, zero_smul, exp_zero, exp_zero, mul_one, one_mul]; rfl
  have hc : Commute ((-s) • T) (s • T) := by
    show _ = _
    ext x
    simp [smul_smul]
  have : exp ((-s) • T) (k s) = m s := by
    simp only [k]
    show (exp ((-s) • T) * exp (s • T)) (m s) = m s
    have e0 : (-s) • T + s • T = 0 := by ext; simp
    rw [← expadd hc, e0, exp_zero]
    rfl
  rw [hconst, hk0] at this
  exact this.symm

end P1

section P1b
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem integral_exp_eq (T : E →L[ℝ] E) :
    ∫ s in (0 : ℝ)..1, exp ((-s) • T) = dexpSeries T := by
  let f : ℕ → C(ℝ, E →L[ℝ] E) := fun k =>
    ⟨fun s => ((-s) ^ k / (k.factorial : ℝ)) • T ^ k, by fun_prop⟩
  have hsum : Summable fun k => ‖(f k).restrict
      (⟨Set.uIcc 0 1, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      (norm_expSeries_summable' (𝕂 := ℝ) T)
    refine (ContinuousMap.norm_le _ (norm_nonneg ((k.factorial⁻¹ : ℝ) • T ^ k))).2 (fun x => ?_)
    have hx := x.2
    simp only [TopologicalSpace.Compacts.coe_mk, Set.uIcc_of_le zero_le_one, Set.mem_Icc] at hx
    simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk, f, norm_smul, norm_div,
      norm_pow, norm_neg, Real.norm_natCast, norm_inv]
    rw [div_eq_mul_inv, mul_comm ((‖(x : ℝ)‖) ^ k)]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖(x : ℝ)‖ ^ k * ‖T ^ k‖ ≤ 1 * ‖T ^ k‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          refine pow_le_one₀ (norm_nonneg _) ?_
          rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
      _ = ‖T ^ k‖ := one_mul _
  have h := intervalIntegral.hasSum_intervalIntegral_of_summable_norm hsum
  have e1 : ∀ s : ℝ, ∑' k, f k s = exp ((-s) • T) := by
    intro s
    rw [congrFun (exp_eq_tsum (𝕂 := ℝ)) ((-s) • T)]
    refine tsum_congr (fun k => ?_)
    show ((-s) ^ k / (k.factorial : ℝ)) • T ^ k = _
    rw [smul_pow, smul_smul]
    congr 1; ring
  have e2 : ∀ k, ∫ s in (0 : ℝ)..1, f k s =
      ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) • T ^ k := by
    intro k
    simp only [f, ContinuousMap.coe_mk]
    rw [intervalIntegral.integral_smul_const]
    congr 1
    have : (fun s : ℝ => (-s) ^ k / (k.factorial : ℝ)) =
        fun s => ((-1) ^ k / (k.factorial : ℝ)) * s ^ k := by
      funext s; rw [neg_pow]; ring
    rw [this, intervalIntegral.integral_const_mul, integral_pow]
    rw [Nat.factorial_succ]; push_cast
    field_simp
    ring
  simp only [e1, e2] at h
  exact h.tsum_eq.symm

end P1b

section P1c
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem duhamel (X H : A) (ε : ℝ) :
    exp (-X) * exp (X + ε • H) - 1 =
      ε • ∫ s in (0 : ℝ)..1, exp (s • (-X)) * H * exp (s • (X + ε • H)) := by
  set Y : A := X + ε • H with hY
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => exp (s • (-X)) * exp (s • Y))
      (ε • (exp (s • (-X)) * H * exp (s • Y))) s := by
    intro s
    have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-X) s
    have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) Y s
    refine HasDerivAt.congr_deriv (h1.mul h2) ?_
    have hc : Commute (exp (s • (-X))) X := ((Commute.refl X).neg_left.smul_left s).exp_left
    rw [hY, add_mul, mul_add, ← mul_assoc (exp (s • (-X))) X, hc.eq, smul_mul_assoc,
      mul_smul_comm]
    simp only [neg_mul, mul_assoc]
    abel
  have hW : Continuous fun s : ℝ => exp (s • (-X)) * H * exp (s • Y) :=
    ((expcont.comp (continuous_id.smul continuous_const)).mul continuous_const).mul
      (expcont.comp (continuous_id.smul continuous_const))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s _ => hd s) ((continuous_const.smul hW).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul] at hint
  rw [hint]
  simp only [one_smul, zero_smul, exp_zero, mul_one]

theorem dir_deriv (X H : A) :
    HasDerivAt (fun ε : ℝ => exp (X + ε • H)) (exp X * dexpSeries (adCLM X) H) 0 := by
  let G : ℝ → A := fun ε => ∫ s in (0 : ℝ)..1, exp (s • (-X)) * H * exp (s • (X + ε • H))
  have hG : Continuous G := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have h1 : Continuous fun p : ℝ × ℝ => exp (p.2 • (-X)) :=
      expcont.comp (continuous_snd.smul continuous_const)
    have h2 : Continuous fun p : ℝ × ℝ => exp (p.2 • (X + p.1 • H)) :=
      expcont.comp (continuous_snd.smul (continuous_const.add (continuous_fst.smul continuous_const)))
    exact (h1.mul continuous_const).mul h2
  have hinv : exp X * exp (-X) = 1 := by
    rw [← expadd (Commute.refl X).neg_right, add_neg_cancel, exp_zero]
  have hrep : ∀ ε : ℝ, exp (X + ε • H) = exp X + ε • (exp X * G ε) := by
    intro ε
    have hd := duhamel X H ε
    have e : exp (-X) * exp (X + ε • H) = 1 + ε • G ε := by rw [← hd]; abel
    calc exp (X + ε • H) = exp X * (exp (-X) * exp (X + ε • H)) := by
          rw [← mul_assoc, hinv, one_mul]
      _ = exp X + ε • (exp X * G ε) := by rw [e, mul_add, mul_one, mul_smul_comm]
  have hG0 : G 0 = dexpSeries (adCLM X) H := by
    simp only [G, zero_smul, add_zero]
    have : ∀ s : ℝ, exp (s • (-X)) * H * exp (s • X) = exp ((-s) • adCLM X) H := conj_eq X H
    simp only [this]
    rw [← ContinuousLinearMap.intervalIntegral_apply
      ((expcont.comp (continuous_id.neg.smul continuous_const)).intervalIntegrable 0 1),
      integral_exp_eq]
  rw [hasDerivAt_iff_tendsto_slope, ← hG0]
  have ht : Filter.Tendsto (fun ε => exp X * G ε) (nhdsWithin 0 {0}ᶜ) (nhds (exp X * G 0)) :=
    ((continuous_const.mul hG).tendsto 0).mono_left nhdsWithin_le_nhds
  refine ht.congr' (eventually_nhdsWithin_of_forall (fun ε hε => ?_))
  rw [slope_def_module, hrep ε, hrep 0, zero_smul, add_zero, add_sub_cancel_left, sub_zero,
    smul_smul, inv_mul_cancel₀ hε, one_smul]

end P1c

theorem part1 (A : Type) [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] (X : A) :
    HasFDerivAt (NormedSpace.exp : A → A)
      ((leftMulCLM (NormedSpace.exp X)).comp (dexpSeries (adCLM X))) X := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  have hD : HasFDerivAt exp (fderiv ℝ exp X) X :=
    (exp_analytic (𝕂 := ℝ) X).differentiableAt.hasFDerivAt
  convert hD using 1
  ext H
  have hl : HasDerivAt (fun ε : ℝ => X + ε • H) H 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add X
  have h1 := hD.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have h2 := dir_deriv X H
  exact h2.unique h1

end OMA.X195w6C

namespace OMA.X195w6C
open OMA.S_mo_481730

theorem part2 (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (U : E ≃ₗᵢ[ℝ] F) (L : E →ₗ[ℝ] E) :
    linearJacobian (U.toLinearEquiv.toLinearMap.comp L) = linearJacobian L := by
  unfold linearJacobian
  congr 1
  have hU : LinearMap.adjoint U.toLinearEquiv.toLinearMap = U.symm.toLinearEquiv.toLinearMap := by
    symm
    rw [LinearMap.eq_adjoint_iff]
    intro x y
    simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
    rw [← U.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  rw [LinearMap.adjoint_comp, hU]
  have := LinearMap.det_conj (L.comp (LinearMap.adjoint L)) U.toLinearEquiv
  rw [← this]
  congr 1
end OMA.X195w6C

namespace OMA.X195w6C
open OMA.S_mo_481730 NormedSpace

theorem coef_int (n : ℕ) : ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * ((n + 2).choose (k + 1) : ℤ)
    = 1 + (-1) ^ n := by
  have h := Int.alternating_sum_range_choose (n := n + 2)
  rw [if_neg (by omega), Finset.sum_range_succ, Finset.sum_range_succ'] at h
  simp only [Nat.choose_self, Nat.choose_zero_right, pow_zero, Nat.cast_one, mul_one] at h
  have h2 : ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (k + 1) * ((n + 2).choose (k + 1) : ℤ) =
      - ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * ((n + 2).choose (k + 1) : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  rw [h2] at h
  have h3 : (-1 : ℤ) ^ (n + 2) = (-1) ^ n := by ring
  rw [h3] at h
  linarith

theorem coef_real (n : ℕ) : ∑ k ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ k / (((k + 1).factorial : ℝ) * ((n - k + 1).factorial : ℝ)) =
    (1 + (-1) ^ n) / ((n + 2).factorial : ℝ) := by
  have hZ := coef_int n
  have hR : ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * ((n + 2).choose (k + 1) : ℝ)
      = 1 + (-1) ^ n := by exact_mod_cast hZ
  rw [eq_div_iff (by positivity), ← hR, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hc := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ n + 2 by omega)
  have he : n + 2 - (k + 1) = n - k + 1 := by omega
  rw [he] at hc
  have hc' : ((n + 2).choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) * ((n - k + 1).factorial : ℝ)
      = ((n + 2).factorial : ℝ) := by exact_mod_cast hc
  rw [← hc']
  field_simp

section P3a
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem dexp_summable (T : E →L[ℝ] E) :
    Summable fun k : ℕ => ‖((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) • T ^ k‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (norm_expSeries_summable' (𝕂 := ℝ) T)
  rw [norm_smul, norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_natCast, norm_inv,
    Real.norm_natCast, one_div]
  exact inv_anti₀ (by positivity) (Nat.cast_le.2 (Nat.factorial_le (Nat.le_succ k)))

theorem neg_pow_smul (T : E →L[ℝ] E) (j : ℕ) : (-T) ^ j = ((-1 : ℝ) ^ j) • T ^ j := by
  rw [show -T = (-1 : ℝ) • T by simp, smul_pow]

theorem dexp_mul_neg (T : E →L[ℝ] E) :
    dexpSeries T * dexpSeries (-T) = evenDexpSeries (T ^ 2) := by
  have hs1 := dexp_summable T
  have hs2 := dexp_summable (-T)
  unfold dexpSeries evenDexpSeries
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs1 hs2]
  have hterm : ∀ n : ℕ, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
      (((-1 : ℝ) ^ kl.1 / ((kl.1 + 1).factorial : ℝ)) • T ^ kl.1) *
      (((-1 : ℝ) ^ kl.2 / ((kl.2 + 1).factorial : ℝ)) • (-T) ^ kl.2) =
      ((1 + (-1) ^ n) / ((n + 2).factorial : ℝ)) • T ^ n := by
    intro n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← coef_real n, Finset.sum_smul]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    dsimp only
    rw [neg_pow_smul, smul_mul_smul_comm, mul_smul_comm, smul_smul, ← pow_add,
      Nat.add_sub_cancel' hk']
    congr 1
    have e : (-1 : ℝ) ^ (n - k) * (-1) ^ (n - k) = 1 := by
      rw [← mul_pow]; norm_num
    field_simp
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hsum := (summable_norm_sum_mul_antidiagonal_of_summable_norm hs1 hs2).of_norm
  rw [show (fun n : ℕ => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
      (((-1 : ℝ) ^ kl.1 / ((kl.1 + 1).factorial : ℝ)) • T ^ kl.1) *
      (((-1 : ℝ) ^ kl.2 / ((kl.2 + 1).factorial : ℝ)) • (-T) ^ kl.2)) =
      fun n : ℕ => ((1 + (-1) ^ n) / ((n + 2).factorial : ℝ)) • T ^ n from funext hterm] at hsum ⊢
  have hi1 : Function.Injective (fun k : ℕ => 2 * k) := by
    intro a b h; simp only at h; omega
  have hi2 : Function.Injective (fun k : ℕ => 2 * k + 1) := by
    intro a b h; simp only at h; omega
  have hEO := tsum_even_add_odd
    (f := fun n : ℕ => ((1 + (-1) ^ n) / ((n + 2).factorial : ℝ)) • T ^ n)
    (hsum.comp_injective hi1) (hsum.comp_injective hi2)
  rw [← hEO]
  have hodd : ∀ k : ℕ, ((1 + (-1) ^ (2 * k + 1)) / ((2 * k + 1 + 2).factorial : ℝ)) •
      T ^ (2 * k + 1) = 0 := by
    intro k
    have : (1 : ℝ) + (-1) ^ (2 * k + 1) = 0 := by rw [pow_succ, pow_mul]; norm_num
    rw [this, zero_div, zero_smul]
  simp only [hodd, tsum_zero, add_zero]
  refine tsum_congr (fun m => ?_)
  have : (1 : ℝ) + (-1) ^ (2 * m) = 2 := by rw [pow_mul]; norm_num
  rw [this, pow_mul]

end P3a

end OMA.X195w6C

namespace OMA.X195w6C
open OMA.S_mo_481730 NormedSpace

section P3b
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem skew_pow (T : E →L[ℝ] E) (hT : IsSkewAdjoint T) (k : ℕ) (x y : E) :
    inner ℝ (((-T) ^ k) x) y = inner ℝ x ((T ^ k) y) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ']
    show inner ℝ (((-T) ^ k) ((-T) x)) y = inner ℝ x (T ((T ^ k) y))
    rw [ih, ContinuousLinearMap.neg_apply, inner_neg_left, hT, neg_neg]

theorem dexp_adj (T : E →L[ℝ] E) (hT : IsSkewAdjoint T) :
    LinearMap.adjoint (dexpSeries T).toLinearMap = (dexpSeries (-T)).toLinearMap := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro x y
  show inner ℝ (dexpSeries (-T) x) y = inner ℝ x (dexpSeries T y)
  have h1 := ((dexp_summable (-T)).of_norm.hasSum).mapL
    ((innerSL ℝ y).comp (ContinuousLinearMap.apply ℝ E x))
  have h2 := ((dexp_summable T).of_norm.hasSum).mapL
    ((innerSL ℝ x).comp (ContinuousLinearMap.apply ℝ E y))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply, ContinuousLinearMap.smul_apply, inner_smul_right] at h1 h2
  rw [real_inner_comm]
  refine h1.unique ?_
  have key : ∀ k : ℕ, (-1 : ℝ) ^ k / ((k + 1).factorial : ℝ) * inner ℝ y (((-T) ^ k) x) =
      (-1 : ℝ) ^ k / ((k + 1).factorial : ℝ) * inner ℝ x ((T ^ k) y) := by
    intro k; rw [real_inner_comm (((-T) ^ k) x) y, skew_pow T hT]
  simp only [key]
  exact h2

theorem eig_nonneg (T : E →L[ℝ] E) (hT : IsSkewAdjoint T) {d : ℕ} (hd : Module.finrank ℝ E = d)
    (hS : (-(T ^ 2).toLinearMap).IsSymmetric) (i : Fin d) : 0 ≤ hS.eigenvalues hd i := by
  set v := hS.eigenvectorBasis hd i
  have hv := hS.apply_eigenvectorBasis hd i
  have hn : ‖v‖ = 1 := (hS.eigenvectorBasis hd).orthonormal.1 i
  have e1 : inner ℝ ((-(T ^ 2).toLinearMap) v) v = hS.eigenvalues hd i := by
    rw [hv, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]; simp
  have e2 : inner ℝ ((-(T ^ 2).toLinearMap) v) v = ‖T v‖ ^ 2 := by
    show inner ℝ (-(T (T v))) v = ‖T v‖ ^ 2
    rw [inner_neg_left, hT, neg_neg, real_inner_self_eq_norm_sq]
  rw [← e1, e2]; positivity

/-- real even series -/
noncomputable def psi (w : ℝ) : ℝ := ∑' m : ℕ, 2 / ((2 * m + 2).factorial : ℝ) * w ^ m

theorem psi_coef_le (m : ℕ) : 2 / ((2 * m + 2).factorial : ℝ) ≤ 1 / (m.factorial : ℝ) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h1 : (m.factorial : ℝ) ≤ ((2 * m + 1).factorial : ℝ) :=
    Nat.cast_le.2 (Nat.factorial_le (by omega))
  have h2 : ((2 * m + 2).factorial : ℝ) = (2 * m + 2 : ℝ) * ((2 * m + 1).factorial : ℝ) := by
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by ring, Nat.factorial_succ]; push_cast; ring
  rw [h2]
  have : (0 : ℝ) ≤ (m.factorial : ℝ) := by positivity
  nlinarith

theorem psi_summable (w : ℝ) : Summable fun m : ℕ => 2 / ((2 * m + 2).factorial : ℝ) * w ^ m := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |w|) (fun m => ?_)
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
    div_eq_mul_one_div (|w| ^ m), mul_comm (|w| ^ m)]
  exact mul_le_mul_of_nonneg_right (psi_coef_le m) (by positivity)

theorem even_summable (W : E →L[ℝ] E) :
    Summable fun m : ℕ => ‖(2 / ((2 * m + 2).factorial : ℝ)) • W ^ m‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    (norm_expSeries_summable' (𝕂 := ℝ) W)
  rw [norm_smul, norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity),
    ← one_div]
  exact psi_coef_le m

theorem even_eig (W : E →L[ℝ] E) (v : E) (μ : ℝ) (hv : W v = μ • v) :
    evenDexpSeries W v = psi μ • v := by
  have h1 := ((even_summable W).of_norm.hasSum).mapL (ContinuousLinearMap.apply ℝ E v)
  have hp : ∀ m : ℕ, (W ^ m) v = μ ^ m • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      show (W ^ m) (W v) = _
      rw [hv, map_smul, ih, smul_smul, pow_succ, mul_comm]
  simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply, hp, smul_smul] at h1
  exact h1.unique ((psi_summable μ).hasSum.smul_const v)

end P3b

end OMA.X195w6C

namespace OMA.X195w6C
open OMA.S_mo_481730 NormedSpace

theorem psi_zero : psi 0 = 1 := by
  unfold psi
  rw [tsum_eq_single 0 (fun m hm => by simp [hm])]
  norm_num

theorem psi_sinc_sq (r : ℝ) (hr : r ≠ 0) : psi (-(r ^ 2)) = realSinc (r / 2) ^ 2 := by
  have hc := Real.hasSum_cos r
  rw [← hasSum_nat_add_iff' 1] at hc
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, one_mul] at hc
  have hs : HasSum (fun m : ℕ => 2 / ((2 * m + 2).factorial : ℝ) * (-(r ^ 2)) ^ m)
      (-2 / r ^ 2 * (Real.cos r - 1)) := by
    have := hc.mul_left (-2 / r ^ 2)
    have e : (fun m : ℕ => 2 / ((2 * m + 2).factorial : ℝ) * (-(r ^ 2)) ^ m) =
        fun i : ℕ => -2 / r ^ 2 * ((-1) ^ (i + 1) * r ^ (2 * (i + 1)) /
          ((2 * (i + 1)).factorial : ℝ)) := by
      funext m
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, neg_pow, pow_succ (-1 : ℝ), pow_add r, ← pow_mul]
      field_simp
    rw [e]; exact this
  rw [psi, hs.tsum_eq, realSinc, if_neg (div_ne_zero hr two_ne_zero)]
  have h1 := Real.cos_sq_add_sin_sq (r / 2)
  have h2 := Real.cos_two_mul (r / 2)
  rw [show 2 * (r / 2) = r by ring] at h2
  rw [h2, div_pow]
  field_simp
  nlinarith [h1]

theorem psi_sinc (l : ℝ) (hl : 0 ≤ l) : psi (-l) = realSinc (Real.sqrt l / 2) ^ 2 := by
  by_cases h0 : l = 0
  · subst h0; simp [psi_zero, realSinc]
  · have hr : Real.sqrt l ≠ 0 := by rw [Real.sqrt_ne_zero hl]; exact h0
    rw [← psi_sinc_sq _ hr, Real.sq_sqrt hl]

theorem abs_sinc_le (t : ℝ) : |realSinc t| ≤ 1 := by
  unfold realSinc
  split_ifs with h
  · simp
  · rw [abs_div, div_le_one (abs_pos.2 h)]; exact Real.abs_sin_le_abs

section P3c
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem det_even (T : E →L[ℝ] E) {d : ℕ} (hd : Module.finrank ℝ E = d)
    (hS : (-(T ^ 2).toLinearMap).IsSymmetric) :
    LinearMap.det (evenDexpSeries (T ^ 2)).toLinearMap = ∏ i, psi (-(hS.eigenvalues hd i)) := by
  classical
  let b := (hS.eigenvectorBasis hd).toBasis
  have hb : ∀ i, b i = hS.eigenvectorBasis hd i := fun i => by simp [b]
  have hact : ∀ i, evenDexpSeries (T ^ 2) (b i) = psi (-(hS.eigenvalues hd i)) • b i := by
    intro i
    apply even_eig
    have hv := hS.apply_eigenvectorBasis hd i
    rw [hb]
    have : (T ^ 2) (hS.eigenvectorBasis hd i) =
        -((-(T ^ 2).toLinearMap) (hS.eigenvectorBasis hd i)) := by
      rw [LinearMap.neg_apply, neg_neg]; rfl
    rw [this, hv]; simp
  rw [← LinearMap.det_toMatrix b]
  have hm : LinearMap.toMatrix b b (evenDexpSeries (T ^ 2)).toLinearMap =
      Matrix.diagonal (fun i => psi (-(hS.eigenvalues hd i))) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply, ContinuousLinearMap.coe_coe, hact,
      map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    by_cases h : j = i
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h), smul_zero]
  rw [hm, Matrix.det_diagonal]

end P3c

end OMA.X195w6C

namespace OMA.X195w6C
open OMA.S_mo_481730 NormedSpace

theorem ivt_sinc (J : ℝ) (h0 : 0 < J) (h1 : J < 1) : ∃ x, 0 < x ∧ realSinc x ^ 2 = J := by
  set a := Real.sqrt (1 - J) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 (by linarith)
  have ha2 : a ^ 2 = 1 - J := Real.sq_sqrt (by linarith)
  have ha1 : a < 1 := by nlinarith
  have hpi : a ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hcont : ContinuousOn (fun t : ℝ => (Real.sin t / t) ^ 2) (Set.Icc a Real.pi) := by
    apply ContinuousOn.pow
    apply ContinuousOn.div Real.continuous_sin.continuousOn continuousOn_id
    intro t ht; exact ne_of_gt (lt_of_lt_of_le ha0 ht.1)
  have hga : J ≤ (Real.sin a / a) ^ 2 := by
    have hs := Real.sin_gt_sub_cube ha0
    have hq : 1 - a ^ 2 / 6 < Real.sin a / a := by
      rw [lt_div_iff₀ ha0]; nlinarith
    have hq0 : 0 < 1 - a ^ 2 / 6 := by nlinarith
    have : (1 - a ^ 2 / 6) ^ 2 ≤ (Real.sin a / a) ^ 2 := by
      exact pow_le_pow_left₀ hq0.le hq.le 2
    nlinarith
  have hgb : (Real.sin Real.pi / Real.pi) ^ 2 ≤ J := by
    rw [Real.sin_pi, zero_div]; nlinarith
  obtain ⟨x, hx, hxJ⟩ := intermediate_value_Icc' hpi hcont ⟨hgb, hga⟩
  have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1
  refine ⟨x, hx0, ?_⟩
  rw [realSinc, if_neg (ne_of_gt hx0)]
  exact hxJ

section P3d
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem two_le_d (T : E →L[ℝ] E) (hT : IsSkewAdjoint T) {d : ℕ} (hd : Module.finrank ℝ E = d)
    (hS : (-(T ^ 2).toLinearMap).IsSymmetric)
    (h1 : ∏ i : Fin d, |realSinc (Real.sqrt (hS.eigenvalues hd i) / 2)| < 1) : 2 ≤ d := by
  have : ∃ i, |realSinc (Real.sqrt (hS.eigenvalues hd i) / 2)| < 1 := by
    by_contra h
    push Not at h
    have : ∏ i : Fin d, |realSinc (Real.sqrt (hS.eigenvalues hd i) / 2)| = 1 :=
      Finset.prod_eq_one (fun i _ => le_antisymm (abs_sinc_le _) (h i))
    linarith
  obtain ⟨i, hi⟩ := this
  have hl : hS.eigenvalues hd i ≠ 0 := by
    intro h; rw [h] at hi; simp [realSinc] at hi
  set v := hS.eigenvectorBasis hd i
  have hn : ‖v‖ = 1 := (hS.eigenvectorBasis hd).orthonormal.1 i
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
  have hv := hS.apply_eigenvectorBasis hd i
  have hTv : T v ≠ 0 := by
    intro h
    have : (-(T ^ 2).toLinearMap) v = 0 := by
      show -(T (T v)) = 0
      rw [h, map_zero, neg_zero]
    rw [this] at hv
    have := hv.symm
    rw [smul_eq_zero] at this
    rcases this with h' | h'
    · exact hl (by simpa using h')
    · exact hv0 h'
  have horth : inner ℝ (T v) v = 0 := by
    have h1 := hT v v
    have h2 : inner ℝ v (T v) = inner ℝ (T v) v := real_inner_comm _ _
    linarith
  by_contra hlt
  push Not at hlt
  have hd1 : d = 1 := by
    have : 0 < d := Fin.pos i
    omega
  have hf : Module.finrank ℝ E = 1 := hd.trans hd1
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' v hv0).1 hf (T v)
  rw [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq, hn] at horth
  simp at horth
  apply hTv
  rw [← hc, horth, zero_smul]

theorem part3d (T : E →L[ℝ] E) (hT : IsSkewAdjoint T) {d : ℕ} (hd : Module.finrank ℝ E = d)
    (hS : (-(T ^ 2).toLinearMap).IsSymmetric) (J : ℝ)
    (hJ : J = ∏ i : Fin d, |realSinc (Real.sqrt (hS.eigenvalues hd i) / 2)|) :
    ∃ (m : ℕ) (α : Fin m → ℝ),
          2 * m ≤ d ∧
          (∀ r : Fin m, 0 < α r) ∧
          J = ∏ r : Fin m, (realSinc (α r / 2)) ^ 2 ∧
          J ≤ 1 ∧
          ((∀ r : Fin m, α r < 2 * Real.pi) → 0 < J) := by
  have hJ1 : J ≤ 1 := hJ ▸ Finset.prod_le_one (fun _ _ => abs_nonneg _)
    (fun i _ => abs_sinc_le _)
  have hJ0 : 0 ≤ J := hJ ▸ Finset.prod_nonneg (fun _ _ => abs_nonneg _)
  rcases eq_or_lt_of_le hJ1 with h1 | h1
  · exact ⟨0, Fin.elim0, by omega, fun r => r.elim0, by simp [h1], hJ1,
      fun _ => by linarith⟩
  · have hd2 : 2 ≤ d := two_le_d T hT hd hS (hJ ▸ h1)
    rcases eq_or_lt_of_le hJ0 with h0 | h0
    · refine ⟨1, fun _ => 2 * Real.pi, by omega, fun _ => by positivity, ?_, hJ1,
        fun h => absurd (h 0) (lt_irrefl _)⟩
      rw [← h0]
      simp [realSinc, Real.pi_ne_zero]
    · obtain ⟨x, hx0, hxJ⟩ := ivt_sinc J h0 h1
      refine ⟨1, fun _ => 2 * x, by omega, fun _ => by linarith, ?_, hJ1, fun _ => h0⟩
      simp only [Finset.univ_unique, Finset.prod_singleton]
      rw [show 2 * x / 2 = x by ring, hxJ]

theorem symS (T : E →L[ℝ] E) (hT : IsSkewAdjoint T) : (-(T ^ 2).toLinearMap).IsSymmetric := by
  intro x y
  show inner ℝ (-(T (T x))) y = inner ℝ x (-(T (T y)))
  rw [inner_neg_left, inner_neg_right, hT (T x) y, hT x (T y), neg_neg]

theorem jac_formula (T : E →L[ℝ] E) (hT : IsSkewAdjoint T) {d : ℕ} (hd : Module.finrank ℝ E = d)
    (hS : (-(T ^ 2).toLinearMap).IsSymmetric) :
    linearJacobian (dexpSeries T).toLinearMap =
      ∏ i : Fin d, |realSinc (Real.sqrt (hS.eigenvalues hd i) / 2)| := by
  have h3a : (dexpSeries T).toLinearMap.comp (LinearMap.adjoint (dexpSeries T).toLinearMap) =
      (evenDexpSeries (T ^ 2)).toLinearMap := by
    rw [dexp_adj T hT, ← dexp_mul_neg]; rfl
  unfold linearJacobian
  rw [h3a, det_even T hd hS]
  have : ∀ i, psi (-(hS.eigenvalues hd i)) =
      |realSinc (Real.sqrt (hS.eigenvalues hd i) / 2)| ^ 2 := fun i => by
    rw [psi_sinc _ (eig_nonneg T hT hd hS i), sq_abs]
  simp only [this, Finset.prod_pow]
  exact Real.sqrt_sq (Finset.prod_nonneg (fun i _ => abs_nonneg _))

end P3d

theorem part3 : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        (d : ℕ) (hd : Module.finrank ℝ E = d)
        (T : E →L[ℝ] E) (hT : IsSkewAdjoint T),
      let L : E →L[ℝ] E := dexpSeries T
      let S : E →ₗ[ℝ] E := -(T ^ 2).toLinearMap
      (∃ hS : S.IsSymmetric,
        L.toLinearMap.comp (LinearMap.adjoint L.toLinearMap) =
          (evenDexpSeries (T ^ 2)).toLinearMap ∧
        (∀ i : Fin d, 0 ≤ hS.eigenvalues hd i) ∧
        linearJacobian L.toLinearMap =
          ∏ i : Fin d, |realSinc (Real.sqrt (hS.eigenvalues hd i) / 2)| ∧
        (∃ (m : ℕ) (α : Fin m → ℝ),
          2 * m ≤ d ∧
          (∀ r : Fin m, 0 < α r) ∧
          linearJacobian L.toLinearMap = ∏ r : Fin m, (realSinc (α r / 2)) ^ 2 ∧
          linearJacobian L.toLinearMap ≤ 1 ∧
          ((∀ r : Fin m, α r < 2 * Real.pi) → 0 < linearJacobian L.toLinearMap))) := by
  intro E _ _ _ d hd T hT _ S
  have hS : S.IsSymmetric := symS T hT
  have hJ := jac_formula T hT hd hS
  refine ⟨hS, ?_, eig_nonneg T hT hd hS, hJ, part3d T hT hd hS _ hJ⟩
  rw [dexp_adj T hT, ← dexp_mul_neg]; rfl

end OMA.X195w6C

namespace OMA.X195w6C
open OMA.S_mo_481730 NormedSpace

theorem cross_apply (v y : EuclideanSpace ℝ (Fin 3)) :
    crossCLM v y = WithLp.toLp 2
      ![v 1 * y 2 - v 2 * y 1, v 2 * y 0 - v 0 * y 2, v 0 * y 1 - v 1 * y 0] := rfl

theorem cross0 (v y : EuclideanSpace ℝ (Fin 3)) : crossCLM v y 0 = v 1 * y 2 - v 2 * y 1 := rfl
theorem cross1 (v y : EuclideanSpace ℝ (Fin 3)) : crossCLM v y 1 = v 2 * y 0 - v 0 * y 2 := rfl
theorem cross2 (v y : EuclideanSpace ℝ (Fin 3)) : crossCLM v y 2 = v 0 * y 1 - v 1 * y 0 := rfl

theorem inner3 (x y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem norm3 (v : EuclideanSpace ℝ (Fin 3)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner3]; ring

theorem cross_skew (v : EuclideanSpace ℝ (Fin 3)) : IsSkewAdjoint (crossCLM v) := by
  intro x y
  rw [inner3, inner3, cross0, cross1, cross2, cross0, cross1, cross2]
  ring

theorem cross_cube (v x : EuclideanSpace ℝ (Fin 3)) :
    crossCLM v (crossCLM v (crossCLM v x)) = -(‖v‖ ^ 2) • crossCLM v x := by
  rw [norm3]
  ext i
  fin_cases i <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, PiLp.smul_apply,
      smul_eq_mul, cross0, cross1, cross2]
    ring

end OMA.X195w6C

namespace OMA.X195w6C
open OMA.S_mo_481730 NormedSpace

theorem traceS (v : EuclideanSpace ℝ (Fin 3)) :
    LinearMap.trace ℝ _ (-(crossCLM v ^ 2).toLinearMap) = 2 * ‖v‖ ^ 2 := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.trace, Fin.sum_univ_three, norm3]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, LinearMap.neg_apply, ContinuousLinearMap.coe_coe, pow_two]
  simp [cross0, cross1, cross2]
  ring

theorem part4 (v : EuclideanSpace ℝ (Fin 3)) :
    IsSkewAdjoint (crossCLM v) ∧
      linearJacobian (dexpSeries (crossCLM v)).toLinearMap = (realSinc (‖v‖ / 2)) ^ 2 := by
  refine ⟨cross_skew v, ?_⟩
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hS := symS (crossCLM v) (cross_skew v)
  rw [jac_formula (crossCLM v) (cross_skew v) hd hS]
  have heig : ∀ i, hS.eigenvalues hd i = 0 ∨ hS.eigenvalues hd i = ‖v‖ ^ 2 := by
    intro i
    set u := hS.eigenvectorBasis hd i
    have hu := hS.apply_eigenvectorBasis hd i
    have hn : ‖u‖ = 1 := (hS.eigenvectorBasis hd).orthonormal.1 i
    have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
    have h4 : (-(crossCLM v ^ 2).toLinearMap) ((-(crossCLM v ^ 2).toLinearMap) u) =
        ‖v‖ ^ 2 • (-(crossCLM v ^ 2).toLinearMap) u := by
      show -(crossCLM v (crossCLM v (-(crossCLM v (crossCLM v u))))) =
        ‖v‖ ^ 2 • -(crossCLM v (crossCLM v u))
      rw [map_neg, map_neg, cross_cube, smul_neg, neg_neg, neg_smul]
    rw [hu, map_smul, hu, smul_smul, smul_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at h4
    rcases h4 with h | h
    · simp only [RCLike.ofReal_real_eq_id, id] at h
      have : hS.eigenvalues hd i * (hS.eigenvalues hd i - ‖v‖ ^ 2) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · left; exact h'
      · right; linarith
    · exact absurd h hu0
  have hsum : ∑ i, hS.eigenvalues hd i = 2 * ‖v‖ ^ 2 := by
    have := LinearMap.IsSymmetric.trace_eq_sum_eigenvalues hd hS
    rw [traceS] at this
    simpa using this.symm
  rw [Fin.sum_univ_three] at hsum
  rw [Fin.prod_univ_three]
  have hsq : Real.sqrt (‖v‖ ^ 2) = ‖v‖ := Real.sqrt_sq (norm_nonneg v)
  have hs0 : realSinc 0 = 1 := by simp [realSinc]
  by_cases hr : ‖v‖ = 0
  · have hz : ∀ i, hS.eigenvalues hd i = 0 := fun i => by
      rcases heig i with h | h
      · exact h
      · rw [h, hr]; ring
    rw [hz, hz, hz, hr]
    simp [hs0]
  · have hr2 : 0 < ‖v‖ ^ 2 := by positivity
    rcases heig 0 with h0 | h0 <;> rcases heig 1 with h1 | h1 <;> rcases heig 2 with h2 | h2 <;>
      rw [h0, h1, h2] at hsum ⊢ <;>
      simp only [Real.sqrt_zero, zero_div, hsq, hs0, abs_one, one_mul, mul_one] <;>
      first
        | (exfalso; linarith)
        | (rw [← sq_abs]; ring)

end OMA.X195w6C

theorem OMA.solution : type_of% @OMA.S_mo_481730.main :=
  ⟨fun A _ _ _ X => OMA.X195w6C.part1 A X, fun E F _ _ _ _ _ _ U L => OMA.X195w6C.part2 E F U L,
    OMA.X195w6C.part3, OMA.X195w6C.part4⟩
