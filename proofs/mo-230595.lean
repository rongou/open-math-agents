import OMAStatements.S_mo_230595
import Mathlib
-- Credit: @pankajarm
-- Proof of all four parts: Thom comparison, Euler sinh product (coefficientwise HasProd via
-- monotone elementary symmetric sums and Complex.tendsto_euler_sin_prod), Mehler/exp Jacobian,
-- and the Gamma class (Taylor series of Gamma at 1 plus the reflection formula).
namespace OMA.X230595

open MvPowerSeries

variable {σ : Type*} [DecidableEq σ]

noncomputable def T (N : ℕ) (a : MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  ∑ d ∈ Finset.range N, C ((1 : ℂ) / d.factorial) * a ^ d

theorem pow_coeff_zero (a : MvPowerSeries σ ℂ) (ha : constantCoeff a = 0) (e : σ →₀ ℕ) (k : ℕ)
    (hk : e.degree < k) : coeff e (a ^ k) = 0 := by
  apply coeff_of_lt_order
  calc ((e.degree : ℕ) : ℕ∞) < k := by exact_mod_cast hk
    _ ≤ (a ^ k).order := le_order_pow_of_constantCoeff_eq_zero k ha

theorem powmul_coeff_zero (a b : MvPowerSeries σ ℂ) (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) (e : σ →₀ ℕ) (k l : ℕ)
    (hk : e.degree < k + l) : coeff e (a ^ k * b ^ l) = 0 := by
  apply coeff_of_lt_order
  calc ((e.degree : ℕ) : ℕ∞) < ((k + l : ℕ) : ℕ∞) := by exact_mod_cast hk
    _ = (k : ℕ∞) + (l : ℕ∞) := by push_cast; rfl
    _ ≤ (a ^ k).order + (b ^ l).order :=
        add_le_add (le_order_pow_of_constantCoeff_eq_zero k ha)
          (le_order_pow_of_constantCoeff_eq_zero l hb)
    _ ≤ (a ^ k * b ^ l).order := le_order_mul

theorem coeff_exp_trunc (a : MvPowerSeries σ ℂ) (ha : constantCoeff a = 0) (e : σ →₀ ℕ)
    (N : ℕ) (hN : e.degree < N) :
    coeff e (PowerSeries.subst a (PowerSeries.exp ℂ)) = coeff e (T N a) := by
  have hs : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha
  rw [PowerSeries.coeff_subst hs]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range N)]
  · unfold T
    rw [map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [coeff_C_mul, PowerSeries.coeff_exp, smul_eq_mul]
    simp
  · intro d hd
    rw [Function.mem_support] at hd
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    apply hd
    rw [pow_coeff_zero a ha e d (by omega), smul_zero]

theorem exp_add (a b : MvPowerSeries σ ℂ) (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    PowerSeries.subst (a + b) (PowerSeries.exp ℂ) =
      PowerSeries.subst a (PowerSeries.exp ℂ) * PowerSeries.subst b (PowerSeries.exp ℂ) := by
  ext e
  obtain ⟨N, hN⟩ : ∃ N, N = e.degree + 1 := ⟨_, rfl⟩
  have hab : constantCoeff (a + b) = 0 := by rw [map_add, ha, hb, add_zero]
  rw [coeff_exp_trunc (a + b) hab e N (by omega), coeff_mul]
  have h2 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, coeff p.1 (PowerSeries.subst a (PowerSeries.exp ℂ)) *
      coeff p.2 (PowerSeries.subst b (PowerSeries.exp ℂ)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, coeff p.1 (T N a) * coeff p.2 (T N b) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h1 : p.1.degree ≤ e.degree := by rw [← hp, map_add]; omega
    have h2 : p.2.degree ≤ e.degree := by rw [← hp, map_add]; omega
    rw [coeff_exp_trunc a ha p.1 N (by omega), coeff_exp_trunc b hb p.2 N (by omega)]
  rw [h2, ← coeff_mul]
  -- now compare truncations
  have L : T N (a + b) = ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range (m + 1),
      C ((1 : ℂ) / (k.factorial * (m - k).factorial)) * (a ^ k * b ^ (m - k)) := by
    unfold T
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hc := Nat.choose_mul_factorial_mul_factorial (show k ≤ m by omega)
    have e1 : (C ((1 : ℂ) / m.factorial) : MvPowerSeries σ ℂ) * (m.choose k : MvPowerSeries σ ℂ) =
        C ((1 : ℂ) / (k.factorial * (m - k).factorial)) := by
      rw [← map_natCast (C (σ := σ) (R := ℂ)), ← map_mul]
      congr 1
      have hf : (m.factorial : ℂ) = (m.choose k : ℂ) * k.factorial * (m - k).factorial := by
        exact_mod_cast hc.symm
      rw [hf]
      have : (m.choose k : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
      have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
      have : ((m - k).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (m - k)).ne'
      field_simp
    rw [← e1]; ring
  have DF := Finset.sum_range_diag_flip N
    (fun k l => (C ((1 : ℂ) / (k.factorial * l.factorial)) : MvPowerSeries σ ℂ) * (a ^ k * b ^ l))
  rw [L, DF]
  have R : T N a * T N b = ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
      C ((1 : ℂ) / (k.factorial * l.factorial)) * (a ^ k * b ^ l) := by
    unfold T
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [one_div, one_div, one_div, mul_inv, map_mul]
    ring
  rw [R, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [map_sum, map_sum]
  apply Finset.sum_subset
  · intro l hl; rw [Finset.mem_range] at hl ⊢; omega
  · intro l hl hl'
    rw [Finset.mem_range] at hl hl'
    rw [coeff_C_mul, powmul_coeff_zero a b ha hb e k l (by omega), mul_zero]

end OMA.X230595
namespace OMA.X230595

open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

noncomputable def sh : PowerSeries ℂ :=
  PowerSeries.mk fun k => if Even k then 1 / (Nat.factorial (k + 1) : ℂ) else 0

theorem F1 : PowerSeries.exp ℂ - PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) =
    PowerSeries.C (2 : ℂ) * (PowerSeries.X * sh) := by
  ext k
  rcases k with _ | j
  · rw [map_sub, PowerSeries.coeff_rescale]; simp
  · rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_exp, sh, PowerSeries.coeff_mk]
    rcases Nat.even_or_odd j with h | h
    · rw [if_pos h, (Even.add_one h).neg_one_pow]
      simp
      ring
    · rw [if_neg (Nat.not_even_iff_odd.mpr h), (Odd.add_one h).neg_one_pow]
      simp

theorem substX_rescale {n : ℕ} (i : Fin n) (c : ℂ) (f : PowerSeries ℂ) :
    PowerSeries.subst (X i : MvPowerSeries (Fin n) ℂ) (PowerSeries.rescale c f) =
      PowerSeries.subst (C c * X i : MvPowerSeries (Fin n) ℂ) f := by
  have hX : PowerSeries.HasSubst (X i : MvPowerSeries (Fin n) ℂ) := PowerSeries.HasSubst.X i
  have hcX : PowerSeries.HasSubst (c • PowerSeries.X : PowerSeries ℂ) :=
    PowerSeries.HasSubst.smul_X' c
  rw [PowerSeries.rescale_eq_subst, PowerSeries.subst_comp_subst_apply hcX hX,
    PowerSeries.subst_smul hX, PowerSeries.subst_X hX, smul_eq_C_mul]

end OMA.X230595
namespace OMA.X230595

open PowerSeries

noncomputable def jj : PowerSeries ℂ :=
  PowerSeries.mk fun k => (-1 : ℂ) ^ k / (Nat.factorial (k + 1) : ℂ)

noncomputable def ee (c : ℂ) : PowerSeries ℂ := rescale c (exp ℂ)

theorem ee_mul (a b : ℂ) : ee a * ee b = ee (a + b) := exp_mul_exp_eq_exp_add a b

theorem ee_zero : ee 0 = 1 := by
  unfold ee; rw [rescale_zero]; simp

theorem ee_one : ee 1 = exp ℂ := by
  unfold ee; rw [rescale_one]; rfl

theorem Fj : X * jj = 1 - ee (-1) := by
  ext k
  rcases k with _ | j
  · unfold ee; rw [map_sub, coeff_rescale]; simp
  · unfold ee
    rw [map_sub, coeff_rescale, coeff_succ_X_mul, coeff_exp, jj, coeff_mk, coeff_one]
    simp only [Nat.add_one_ne_zero, if_false, pow_succ]
    simp
    ring

theorem F4 : rescale (2 : ℂ) jj * rescale (-2 : ℂ) jj = sh ^ 2 := by
  have h1 : (2 * X) * rescale (2 : ℂ) jj = 1 - ee (-2) := by
    have := congrArg (rescale (2 : ℂ)) Fj
    rw [map_mul, rescale_X, map_sub, map_one, ee, rescale_rescale] at this
    rw [show (2 : PowerSeries ℂ) = C (2 : ℂ) from (map_ofNat C 2).symm, this, ee]; norm_num
  have h2 : (-2 * X) * rescale (-2 : ℂ) jj = 1 - ee 2 := by
    have := congrArg (rescale (-2 : ℂ)) Fj
    rw [map_mul, rescale_X, map_sub, map_one, ee, rescale_rescale] at this
    rw [show (-2 : PowerSeries ℂ) = C (-2 : ℂ) by rw [map_neg, map_ofNat], this, ee]; norm_num
  have h3 : ee 2 * ee (-2) = 1 := by rw [ee_mul]; norm_num; exact ee_zero
  have h4 : ee 1 - ee (-1) = 2 * (X * sh) := by
    rw [ee_one, ee, F1, map_ofNat]
  have h5 : ee 1 * ee 1 = ee 2 := by rw [ee_mul]; norm_num
  have h6 : ee (-1) * ee (-1) = ee (-2) := by rw [ee_mul]; norm_num
  have h7 : ee 1 * ee (-1) = 1 := by rw [ee_mul]; norm_num; exact ee_zero
  have key : (X : PowerSeries ℂ) ^ 2 * (4 * (rescale (2 : ℂ) jj * rescale (-2 : ℂ) jj - sh ^ 2)) = 0 := by
    linear_combination (2 * X * rescale (-2 : ℂ) jj) * h1 - (1 - ee (-2)) * h2
      + (ee 1 - ee (-1) + 2 * (X * sh)) * h4 - h3 - h5 - h6 + 2 * h7
  have hX : (X : PowerSeries ℂ) ^ 2 ≠ 0 := pow_ne_zero _ X_ne_zero
  have h4' : (4 : PowerSeries ℂ) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    rw [map_ofNat, map_zero] at this
    norm_num at this
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h hX
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h h4'
    · exact sub_eq_zero.mp h

end OMA.X230595
namespace OMA.X230595

open MvPowerSeries OMA.S_mo_230595

variable {n : ℕ}

noncomputable def lin (w : Fin n → ℤ) : Series n := ∑ i, C (w i : ℂ) * X i

theorem lin_add (w w' : Fin n → ℤ) : lin (w + w') = lin w + lin w' := by
  simp [lin, Finset.sum_add_distrib, add_mul]

theorem lin_const (w : Fin n → ℤ) : constantCoeff (lin w) = 0 := by
  simp [lin]

noncomputable def EE (w : Fin n → ℤ) : Series n := PowerSeries.subst (lin w) (PowerSeries.exp ℂ)

theorem EE_add (w w' : Fin n → ℤ) : EE (w + w') = EE w * EE w' := by
  unfold EE; rw [lin_add, exp_add _ _ (lin_const w) (lin_const w')]

theorem EE_zero : EE (0 : Fin n → ℤ) = 1 := by
  unfold EE
  have : lin (0 : Fin n → ℤ) = 0 := by simp [lin]
  rw [this, PowerSeries.subst_zero_eq_C_constantCoeff]
  simp

noncomputable def EHom (n : ℕ) : Multiplicative (Fin n → ℤ) →* Series n where
  toFun w := EE w.toAdd
  map_one' := EE_zero
  map_mul' a b := EE_add a.toAdd b.toAdd

noncomputable def chH (n : ℕ) : Rep n →ₐ[ℤ] Series n :=
  AddMonoidAlgebra.lift ℤ (Series n) (Fin n → ℤ) (EHom n)

theorem ch_eq (V : Rep n) : ch V = chH n V := by
  unfold chH
  rw [AddMonoidAlgebra.lift_apply']
  unfold ch
  apply Finsupp.sum_congr
  intro w _
  simp only [EHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, EE, lin, eq_intCast]
  rw [← map_intCast (C (σ := Fin n) (R := ℂ))]

theorem ch_mul (V W : Rep n) : ch (V * W) = ch V * ch W := by
  rw [ch_eq, ch_eq, ch_eq, map_mul]

theorem ch_one : ch (1 : Rep n) = 1 := by
  rw [ch_eq, map_one]

theorem lin_single (i : Fin n) (c : ℤ) : lin (Pi.single i c) = C (c : ℂ) * X i := by
  unfold lin
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem ch_single (i : Fin n) (c : ℤ) :
    ch (AddMonoidAlgebra.single (Pi.single i c) (1 : ℤ) : Rep n) =
      PowerSeries.subst (X i : Series n) (PowerSeries.rescale (c : ℂ) (PowerSeries.exp ℂ)) := by
  rw [ch_eq, chH, AddMonoidAlgebra.lift_single, substX_rescale]
  simp only [EHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, EE, lin_single]
  first | exact one_smul ℤ _ | exact one_zsmul _ | simp [Algebra.smul_def]

noncomputable def PP (n : ℕ) : Series n := ∏ i : Fin n, PowerSeries.subst (X i : Series n) sh

theorem ch_spin : ch (spinDifference n) = (∏ i : Fin n, root i) * PP n := by
  unfold spinDifference
  rw [ch_eq, map_prod, PP]
  unfold root
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_sub, ← ch_eq, ← ch_eq, ch_single, ch_single]
  have hX : PowerSeries.HasSubst (X i : Series n) := PowerSeries.HasSubst.X i
  rw [← PowerSeries.subst_sub hX]
  push_cast
  rw [PowerSeries.rescale_one]
  erw [F1]
  rw [PowerSeries.subst_mul hX, PowerSeries.subst_mul hX, PowerSeries.subst_X hX,
    PowerSeries.subst_C]
  rw [show (C (2 : ℂ) : Series n) = 2 from map_ofNat _ 2]
  ring

end OMA.X230595
namespace OMA.X230595

open MvPowerSeries OMA.S_mo_230595

variable {n : ℕ}

theorem sh_const : PowerSeries.constantCoeff sh = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, sh, PowerSeries.coeff_mk]; simp

theorem aHat_PP : aHat n * PP n = 1 := by
  unfold aHat PP
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  have hX : PowerSeries.HasSubst (X i : Series n) := PowerSeries.HasSubst.X i
  rw [← PowerSeries.subst_mul hX]
  have : (PowerSeries.mk fun k => if Even k then 1 / (Nat.factorial (k + 1) : ℂ) else 0)⁻¹ * sh = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [← sh]; rw [sh_const]; exact one_ne_zero)
  rw [this]
  rw [show (1 : PowerSeries ℂ) = PowerSeries.C (1 : ℂ) from (map_one _).symm, PowerSeries.subst_C]
  simp

theorem PP_const : constantCoeff (PP n) = 1 := by
  unfold PP
  rw [map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_subst_single]
  simp [sh_const]

theorem mulPP_iff (A : Series n) : A * PP n = 1 ↔ A = aHat n := by
  constructor
  · intro h
    calc A = A * (PP n * aHat n) := by rw [mul_comm (PP n), aHat_PP, mul_one]
      _ = (A * PP n) * aHat n := by ring
      _ = aHat n := by rw [h, one_mul]
  · rintro rfl; exact aHat_PP

theorem root_prod_ne : (∏ i : Fin n, root i) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i _
  unfold root
  refine mul_ne_zero ?_ ?_
  rotate_left
  · intro h
    have := congrArg (coeff (Finsupp.single i 1)) h
    simp [coeff_X] at this
  intro h
  have := congrArg constantCoeff h
  rw [map_ofNat, map_zero] at this
  norm_num at this

theorem part1 (A : Series n) : CorrectsThom A ↔ A = aHat n := by
  rw [← mulPP_iff]
  constructor
  · intro h
    have h1 := h 1
    rw [one_mul, ch_one, one_mul, ch_spin] at h1
    have h2 : (∏ i : Fin n, root i) * (A * PP n - 1) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 root_prod_ne
    · exact sub_eq_zero.mp h3
  · intro h V
    rw [ch_mul, ch_spin]
    calc A * (ch V * ((∏ i : Fin n, root i) * PP n)) =
        ch V * (∏ i : Fin n, root i) * (A * PP n) := by ring
      _ = _ := by rw [h, mul_one]

theorem expJ : expJacobian n = PP n ^ 2 := by
  unfold expJacobian PP
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hX : PowerSeries.HasSubst (X i : Series n) := PowerSeries.HasSubst.X i
  have r1 : root i = (C (2 : ℂ) * X i : Series n) := by
    unfold root; rw [map_ofNat]
  have r2 : -root i = (C (-2 : ℂ) * X i : Series n) := by
    unfold root; rw [map_neg, map_ofNat]; ring
  rw [r2, r1, ← substX_rescale, ← substX_rescale, ← PowerSeries.subst_mul hX,
    ← PowerSeries.subst_pow hX]
  congr 1
  exact F4

theorem part3 (A : Series n) : (constantCoeff A = 1 ∧ A ^ 2 * expJacobian n = 1) ↔ A = aHat n := by
  rw [expJ, ← mulPP_iff]
  constructor
  · rintro ⟨hc, h⟩
    have h2 : (A * PP n - 1) * (A * PP n + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact sub_eq_zero.mp h3
    · exfalso
      have := congrArg constantCoeff h3
      rw [map_add, map_mul, hc, PP_const, map_one, map_zero] at this
      norm_num at this
  · intro h
    refine ⟨?_, by linear_combination (A * PP n + 1) * h⟩
    have := congrArg constantCoeff h
    rw [map_mul, PP_const, map_one, mul_one] at this
    exact this

end OMA.X230595


namespace OMA.X230595

open PowerSeries

def Reps (F : PowerSeries ℂ) (r : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ < r → Summable (fun m => ‖coeff m F * z ^ m‖) ∧
    HasSum (fun m => coeff m F * z ^ m) (f z)

theorem reps_mono {F : PowerSeries ℂ} {r r' : ℝ} {f : ℂ → ℂ} (h : Reps F r f) (hr : r' ≤ r) :
    Reps F r' f := fun z hz => h z (lt_of_lt_of_le hz hr)

theorem reps_unique {F G : PowerSeries ℂ} {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hF : Reps F r f) (hG : Reps G r f) : F = G := by
  set d : ℕ → ℂ := fun m => coeff m F - coeff m G with hd
  set ρ : NNReal := ⟨r / 2, by positivity⟩ with hρ
  have hρv : (ρ : ℝ) = r / 2 := rfl
  have hρpos : (0 : ℝ) < ρ := by rw [hρv]; positivity
  have hρr : ((ρ : ℝ) : ℝ) < r := by rw [hρv]; linarith
  have hρz : ‖((ρ : ℝ) : ℂ)‖ = (ρ : ℝ) := by simp
  set p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ d with hp
  have hs : Summable fun n => ‖p n‖ * (ρ : ℝ) ^ n := by
    have h1 := (hF _ (by rw [hρz]; exact hρr)).1
    have h2 := (hG _ (by rw [hρz]; exact hρr)).1
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h1.add h2)
    rw [hp, FormalMultilinearSeries.ofScalars_norm, hd]
    simp only [norm_mul, norm_pow, hρz]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
  have hrad : (ρ : ENNReal) ≤ p.radius := p.le_radius_of_summable_norm hs
  have hpos : 0 < p.radius := lt_of_lt_of_le (ENNReal.coe_pos.mpr (NNReal.coe_pos.mp hρpos)) hrad
  have H := (p.hasFPowerSeriesOnBall hpos).hasFPowerSeriesAt
  have hev : p.sum =ᶠ[nhds 0] 0 := by
    have : Metric.ball (0 : ℂ) (ρ : ℝ) ∈ nhds (0 : ℂ) := Metric.ball_mem_nhds _ hρpos
    filter_upwards [this] with z hz
    rw [mem_ball_zero_iff] at hz
    have hz' : ‖z‖ < r := lt_trans hz hρr
    have e1 : p.sum z = ∑' n, d n • z ^ n := by
      rw [hp]; exact FormalMultilinearSeries.ofScalars_sum_eq d z
    rw [e1, Pi.zero_apply]
    have := ((hF z hz').2.sub (hG z hz').2)
    rw [sub_self] at this
    rw [← this.tsum_eq]
    congr 1; ext n; simp [hd, smul_eq_mul, sub_mul]
  have H0 : HasFPowerSeriesAt 0 p 0 := H.congr hev
  have hp0 : p = 0 := H0.eq_zero
  rw [hp, FormalMultilinearSeries.ofScalars_series_eq_zero] at hp0
  ext m
  have := congrFun hp0 m
  simp only [hd, Pi.zero_apply] at this
  exact sub_eq_zero.mp this

theorem reps_mul {F G : PowerSeries ℂ} {r : ℝ} {f g : ℂ → ℂ}
    (hF : Reps F r f) (hG : Reps G r g) : Reps (F * G) r (fun z => f z * g z) := by
  intro z hz
  obtain ⟨hFs, hFh⟩ := hF z hz
  obtain ⟨hGs, hGh⟩ := hG z hz
  have key : ∀ m, coeff m (F * G) * z ^ m =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m, (coeff kl.1 F * z ^ kl.1) * (coeff kl.2 G * z ^ kl.2) := by
    intro m
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    rw [← hkl, pow_add]; ring
  simp_rw [key]
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hFs hGs
  refine ⟨hs, ?_⟩
  have := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hFs hGs
  rw [hFh.tsum_eq, hGh.tsum_eq] at this
  rw [this]
  exact (hs.of_norm).hasSum

theorem reps_rescale {F : PowerSeries ℂ} {r : ℝ} {f : ℂ → ℂ} (hF : Reps F r f) (a : ℂ)
    (ha : a ≠ 0) : Reps (rescale a F) (r / ‖a‖) (fun z => f (a * z)) := by
  intro z hz
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hz' : ‖a * z‖ < r := by
    rw [norm_mul]; rw [lt_div_iff₀ hna] at hz; linarith
  have e : ∀ m, coeff m (rescale a F) * z ^ m = coeff m F * (a * z) ^ m := by
    intro m; rw [coeff_rescale, mul_pow]; ring
  simp_rw [e]
  exact hF _ hz'

theorem reps_one (r : ℝ) : Reps (1 : PowerSeries ℂ) r (fun _ => 1) := by
  intro z _
  have e : (fun m => coeff m (1 : PowerSeries ℂ) * z ^ m) = fun m => if m = 0 then 1 else 0 := by
    ext m; rw [coeff_one]; split_ifs with h <;> simp [h]
  rw [e]
  refine ⟨?_, ?_⟩
  · apply summable_of_ne_finset_zero (s := {0})
    intro m hm; simp at hm; simp [hm]
  · convert hasSum_ite_eq 0 (1 : ℂ) using 1

theorem summable_norm_of_summable {a : ℕ → ℂ} {r : ℝ}
    (h : ∀ z : ℂ, ‖z‖ < r → Summable (fun m => a m * z ^ m)) (z : ℂ) (hz : ‖z‖ < r) :
    Summable (fun m => ‖a m * z ^ m‖) := by
  set s : ℝ := (‖z‖ + r) / 2 with hs
  have hs0 : 0 < s := by have := norm_nonneg z; rw [hs]; linarith
  have hzs : ‖z‖ < s := by rw [hs]; linarith
  have hsr : s < r := by rw [hs]; linarith
  clear_value s
  have hw : ‖(s : ℂ)‖ = s := by simp [abs_of_pos hs0]
  have hsum := h (s : ℂ) (by rw [hw]; exact hsr)
  have ht := hsum.tendsto_atTop_zero
  have hev : ∀ᶠ m in Filter.atTop, ‖a m * (s : ℂ) ^ m‖ ≤ 1 := by
    have := ht.norm
    rw [norm_zero] at this
    exact (this.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  have hq : ‖z‖ / s < 1 := by rw [div_lt_one hs0]; exact hzs
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (by positivity) hq) ?_
  filter_upwards [hev] with m hm
  rw [norm_norm]
  have e : ‖a m * z ^ m‖ = ‖a m * (s : ℂ) ^ m‖ * (‖z‖ / s) ^ m := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, hw, div_pow]
    field_simp
  rw [e]
  exact mul_le_of_le_one_left (by positivity) hm

noncomputable def shf (z : ℂ) : ℂ := if z = 0 then 1 else Complex.sinh z / z


theorem reps_sh (r : ℝ) : Reps sh r shf := by
  intro z _
  refine ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (Real.summable_pow_div_factorial ‖z‖)
    rw [sh, coeff_mk, norm_mul, norm_pow]
    split_ifs
    · rw [norm_div, norm_one, Complex.norm_natCast, div_mul_eq_mul_div, one_mul]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast Nat.factorial_le (Nat.le_succ m)
    · rw [norm_zero, zero_mul]; positivity
  · by_cases hz : z = 0
    · subst hz
      rw [shf, if_pos rfl]
      convert hasSum_ite_eq 0 (1 : ℂ) using 1
      ext m
      rcases m with _ | m
      · simp [sh]
      · simp
    · rw [shf, if_neg hz]
      have h1 := (Complex.hasSum_sinh z).div_const z
      have e1 : (fun n : ℕ => z ^ (2 * n + 1) / ((2 * n + 1).factorial : ℂ) / z) =
          fun n => coeff (2 * n) sh * z ^ (2 * n) := by
        ext n
        rw [sh, coeff_mk, if_pos (even_two_mul n), pow_succ]
        field_simp
      rw [e1] at h1
      have inj : Function.Injective (fun n : ℕ => 2 * n) := fun a b h => by simpa using h
      refine (inj.hasSum_iff ?_).mp h1
      intro m hm
      have hodd : ¬ Even m := by
        rintro ⟨k, rfl⟩; exact hm ⟨k, by simp; ring⟩
      rw [sh, coeff_mk, if_neg hodd, zero_mul]

noncomputable def gg : PowerSeries ℂ :=
  PowerSeries.mk fun k => iteratedDeriv k Complex.Gamma 1 / (Nat.factorial k : ℂ)

theorem reps_gg : Reps gg 1 (fun z => Complex.Gamma (1 + z)) := by
  have hd : DifferentiableOn ℂ Complex.Gamma (Metric.ball 1 1) := by
    intro s hs
    apply DifferentiableAt.differentiableWithinAt
    apply Complex.differentiableAt_Gamma
    intro m hm
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have h1 : |(s - 1).re| ≤ ‖s - 1‖ := Complex.abs_re_le_norm _
    rw [hm] at hs
    have e : ‖(-(m:ℂ)) - 1‖ = (m:ℝ) + 1 := by
      rw [show (-(m:ℂ)) - 1 = -((m + 1 : ℕ) : ℂ) by push_cast; ring, norm_neg, Complex.norm_natCast]
      push_cast; ring
    rw [e] at hs
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hsum : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun m => coeff m gg * z ^ m) (Complex.Gamma (1 + z)) := by
    intro z hz
    have hz' : 1 + z ∈ Metric.ball (1 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_eq_norm]; simpa using hz
    have := Complex.hasSum_taylorSeries_on_ball hd hz'
    have e : (fun m => coeff m gg * z ^ m) = fun n : ℕ =>
        ((n.factorial : ℂ))⁻¹ • (1 + z - 1) ^ n • iteratedDeriv n Complex.Gamma 1 := by
      ext n
      rw [gg, coeff_mk, smul_eq_mul, smul_eq_mul, add_sub_cancel_left]
      field_simp
    rw [e]; exact this
  intro z hz
  exact ⟨summable_norm_of_summable (fun w hw => (hsum w hw).summable) z hz, hsum z hz⟩

end OMA.X230595

namespace OMA.X230595

open PowerSeries

theorem sinh_ne_zero_small (z : ℂ) (hz0 : z ≠ 0) (hz : ‖z‖ < 1) : Complex.sinh z ≠ 0 := by
  intro h
  have h2 : Complex.sin (z * Complex.I) = 0 := by rw [Complex.sin_mul_I, h, zero_mul]
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h2
  have hn : ‖z * Complex.I‖ = ‖z‖ := by rw [norm_mul, Complex.norm_I, mul_one]
  rw [hk] at hn
  by_cases hk0 : k = 0
  · subst hk0
    simp at hk
    exact hz0 hk
  · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at hn
    have : ‖(k : ℂ)‖ = |(k : ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    rw [this] at hn
    have := Real.pi_gt_three
    nlinarith

theorem gamma_ident (c : ℂ) (hc : c = 1 / (2 * (Real.pi : ℂ) * Complex.I)) (z : ℂ) (hz : ‖z‖ < 1) :
    Complex.Gamma (1 + 2 * c * z) * Complex.Gamma (1 + 2 * (-c) * z) * shf z = 1 := by
  by_cases hz0 : z = 0
  · subst hz0; simp [shf]
  have hs := sinh_ne_zero_small z hz0 hz
  rw [shf, if_neg hz0]
  set w := 2 * c * z with hw
  have hw0 : w ≠ 0 := by
    rw [hw, hc]
    have := Real.pi_pos
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr this.ne'
    simp [Complex.I_ne_zero, this, hz0]
  have e1 : 1 + 2 * (-c) * z = 1 - w := by rw [hw]; ring
  rw [e1, add_comm, Complex.Gamma_add_one w hw0, mul_assoc w, Complex.Gamma_mul_Gamma_one_sub]
  have e2 : (Real.pi : ℂ) * w = -(z * Complex.I) := by
    rw [hw, hc]
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp
    ring_nf
    rw [Complex.I_sq]; ring
  rw [e2, Complex.sin_neg, Complex.sin_mul_I]
  have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [hw, hc]
  field_simp
  ring_nf
  rw [Complex.I_sq]

theorem norm_two_c (c : ℂ) (hc : c = 1 / (2 * (Real.pi : ℂ) * Complex.I)) : ‖2 * c‖ = 1 / Real.pi := by
  rw [hc]
  simp [abs_of_pos Real.pi_pos]
  field_simp

theorem U4 (c : ℂ) (hc : c = 1 / (2 * (Real.pi : ℂ) * Complex.I)) :
    rescale (2 * c) gg * rescale (2 * (-c)) gg * sh = 1 := by
  have hn := norm_two_c c hc
  have hc0 : 2 * c ≠ 0 := by
    intro h; rw [h, norm_zero] at hn; have := Real.pi_pos; simp at hn; linarith
  have hc1 : 2 * (-c) ≠ 0 := by rw [mul_neg]; exact neg_ne_zero.mpr hc0
  have hn' : ‖2 * (-c)‖ = 1 / Real.pi := by rw [mul_neg, norm_neg, hn]
  have hr : (1 : ℝ) ≤ 1 / (1 / Real.pi) := by
    rw [one_div_one_div]; linarith [Real.pi_gt_three]
  have R1 := reps_mono (reps_rescale reps_gg (2 * c) hc0) (hn ▸ hr)
  have R2 := reps_mono (reps_rescale reps_gg (2 * (-c)) hc1) (hn' ▸ hr)
  have R := reps_mul (reps_mul R1 R2) (reps_sh 1)
  have R' : Reps (rescale (2 * c) gg * rescale (2 * (-c)) gg * sh) 1 (fun _ => 1) := by
    intro z hz
    have := R z hz
    simp only at this
    rw [gamma_ident c hc z hz] at this
    exact this
  exact reps_unique one_pos R' (reps_one 1)

theorem U4' (c : ℂ) (hc : c = 1 / (2 * (Real.pi : ℂ) * Complex.I)) :
    rescale (2 * c) gg * rescale (2 * (-c)) gg = sh⁻¹ := by
  have h := U4 c hc
  have hsh : sh * sh⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [sh])
  calc rescale (2 * c) gg * rescale (2 * (-c)) gg
      = rescale (2 * c) gg * rescale (2 * (-c)) gg * (sh * sh⁻¹) := by rw [hsh, mul_one]
    _ = sh⁻¹ := by rw [← mul_assoc, h, one_mul]

end OMA.X230595

namespace OMA.X230595

open PowerSeries
open scoped MvPowerSeries.WithPiTopology

theorem G1 {R : Type*} [CommSemiring R] (b : ℕ → R) (y : R) (s : Finset ℕ) :
    ∏ k ∈ s, (1 + b k * y) = ∑ t ∈ s.powerset, (∏ k ∈ t, b k) * y ^ t.card := by
  have := Finset.prod_add (fun k => b k * y) (fun _ => (1 : R)) s
  simp only [Finset.prod_const_one, mul_one] at this
  rw [show (∏ k ∈ s, (1 + b k * y)) = ∏ k ∈ s, (b k * y + 1) by
    refine Finset.prod_congr rfl fun k _ => add_comm _ _, this]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const]

noncomputable def bb (k : ℕ) : ℝ := (Real.pi ^ 2)⁻¹ * (((k : ℝ) + 1) ^ 2)⁻¹

theorem bb_nonneg (k : ℕ) : 0 ≤ bb k := by unfold bb; positivity

theorem bb_summable : Summable bb := by
  have h : Summable (fun k : ℕ => (((k : ℝ) + 1) ^ 2)⁻¹) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    simpa using this
  exact h.mul_left _

noncomputable def eps (s : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ t ∈ s.powerset with 2 * t.card = m, ∏ k ∈ t, bb k

noncomputable def fac (k : ℕ) : PowerSeries ℂ := 1 + C ((bb k : ℝ) : ℂ) * X ^ 2

theorem coeff_prod_fac (s : Finset ℕ) (m : ℕ) :
    coeff m (∏ k ∈ s, fac k) = ((eps s m : ℝ) : ℂ) := by
  have h := G1 (fun k => C ((bb k : ℝ) : ℂ)) (X ^ 2 : PowerSeries ℂ) s
  simp only [fac]
  rw [h, map_sum, eps, Finset.sum_filter, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← map_prod, ← pow_mul, coeff_C_mul_X_pow]
  by_cases ht : 2 * t.card = m
  · rw [if_pos ht.symm, if_pos ht, Complex.ofReal_prod]
  · rw [if_neg (Ne.symm ht), if_neg ht, Complex.ofReal_zero]

theorem eps_nonneg (s : Finset ℕ) (m : ℕ) : 0 ≤ eps s m :=
  Finset.sum_nonneg fun t _ => Finset.prod_nonneg fun k _ => bb_nonneg k

theorem eps_mono {s s' : Finset ℕ} (h : s ⊆ s') (m : ℕ) : eps s m ≤ eps s' m := by
  unfold eps
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.powerset_mono.mpr h)
  · intro t _ _; exact Finset.prod_nonneg fun k _ => bb_nonneg k

noncomputable def Eb : ℝ := Real.exp (∑' k, bb k)

theorem eps_le (s : Finset ℕ) (m : ℕ) : eps s m ≤ Eb := by
  have h1 : eps s m ≤ ∑ t ∈ s.powerset, ∏ k ∈ t, bb k := by
    unfold eps
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro t _ _; exact Finset.prod_nonneg fun k _ => bb_nonneg k
  have h2 : ∑ t ∈ s.powerset, ∏ k ∈ t, bb k = ∏ k ∈ s, (1 + bb k * 1) := by
    rw [G1]; simp
  have h3 : ∏ k ∈ s, (1 + bb k * 1) ≤ ∏ k ∈ s, Real.exp (bb k) := by
    apply Finset.prod_le_prod
    · intro k _; have := bb_nonneg k; positivity
    · intro k _; rw [mul_one, add_comm]; exact Real.add_one_le_exp _
  have h4 : ∏ k ∈ s, Real.exp (bb k) ≤ Eb := by
    rw [← Real.exp_sum, Eb, Real.exp_le_exp]
    exact bb_summable.sum_le_tsum s (fun k _ => bb_nonneg k)
  linarith

theorem eps_eval (s : Finset ℕ) (z : ℂ) :
    ∑' m, ((eps s m : ℝ) : ℂ) * z ^ m = ∏ k ∈ s, (1 + ((bb k : ℝ) : ℂ) * z ^ 2) := by
  rw [G1]
  rw [tsum_eq_sum (s := Finset.range (2 * s.card + 1))]
  · have hm : ∀ t ∈ s.powerset, 2 * t.card ∈ Finset.range (2 * s.card + 1) := by
      intro t ht
      rw [Finset.mem_powerset] at ht
      have := Finset.card_le_card ht
      rw [Finset.mem_range]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [eps, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_filter] at ht
    rw [Complex.ofReal_prod, ← pow_mul, ht.2]
  · intro m hm
    rw [Finset.mem_range] at hm
    rw [eps, Finset.sum_eq_zero, Complex.ofReal_zero, zero_mul]
    intro t ht
    rw [Finset.mem_filter, Finset.mem_powerset] at ht
    have := Finset.card_le_card ht.1
    omega

noncomputable def qq (m : ℕ) : ℝ := ⨆ N : ℕ, eps (Finset.range N) m

theorem qq_bdd (m : ℕ) : BddAbove (Set.range fun N : ℕ => eps (Finset.range N) m) :=
  ⟨Eb, by rintro _ ⟨N, rfl⟩; exact eps_le _ _⟩

theorem eps_le_qq (s : Finset ℕ) (m : ℕ) : eps s m ≤ qq m := by
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
  exact le_trans (eps_mono hN m) (le_ciSup (qq_bdd m) N)

theorem qq_nonneg (m : ℕ) : 0 ≤ qq m := le_trans (eps_nonneg ∅ m) (eps_le_qq ∅ m)

theorem qq_le (m : ℕ) : qq m ≤ Eb := ciSup_le fun N => eps_le _ _

theorem tendsto_eps_range (m : ℕ) :
    Filter.Tendsto (fun N => eps (Finset.range N) m) Filter.atTop (nhds (qq m)) :=
  tendsto_atTop_ciSup (fun a b h => eps_mono (Finset.range_mono h) m) (qq_bdd m)

theorem tendsto_eps (m : ℕ) :
    Filter.Tendsto (fun s => eps s m) Filter.atTop (nhds (qq m)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨N, hN⟩ := exists_lt_of_lt_ciSup ha
    filter_upwards [Filter.eventually_ge_atTop (Finset.range N)] with s hs
    exact lt_of_lt_of_le hN (eps_mono hs m)
  · intro b hb
    exact Filter.Eventually.of_forall fun s => lt_of_le_of_lt (eps_le_qq s m) hb

theorem euler_sinh (z : ℂ) :
    Filter.Tendsto (fun N => ∏ k ∈ Finset.range N, (1 + ((bb k : ℝ) : ℂ) * z ^ 2))
      Filter.atTop (nhds (shf z)) := by
  by_cases hz : z = 0
  · subst hz
    simp only [shf]
    have : (fun N => ∏ k ∈ Finset.range N, (1 + ((bb k : ℝ) : ℂ) * (0 : ℂ) ^ 2)) = fun _ => 1 := by
      ext N; simp
    rw [this]; exact tendsto_const_nhds
  rw [shf, if_neg hz]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have H := Complex.tendsto_euler_sin_prod (z * Complex.I / Real.pi)
  have e1 : (Real.pi : ℂ) * (z * Complex.I / Real.pi) = z * Complex.I := by field_simp
  rw [e1, Complex.sin_mul_I] at H
  have H2 := H.div_const (z * Complex.I)
  have hzi : z * Complex.I ≠ 0 := mul_ne_zero hz Complex.I_ne_zero
  rw [show Complex.sinh z * Complex.I / (z * Complex.I) = Complex.sinh z / z by
    field_simp] at H2
  refine H2.congr fun N => ?_
  rw [mul_div_cancel_left₀ _ hzi]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [bb]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]; ring

end OMA.X230595

namespace OMA.X230595

open PowerSeries
open scoped MvPowerSeries.WithPiTopology

theorem reps_Q : Reps (PowerSeries.mk fun m => ((qq m : ℝ) : ℂ)) (1 / 2) shf := by
  intro z hz
  have hb : ∀ (x : ℝ) (m : ℕ), 0 ≤ x → x ≤ Eb → ‖(x : ℂ) * z ^ m‖ ≤ Eb * (1 / 2) ^ m := by
    intro x m hx hxE
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
    exact mul_le_mul hxE (pow_le_pow_left₀ (norm_nonneg _) hz.le m) (by positivity)
      (le_trans hx hxE)
  have hsumb : Summable (fun m : ℕ => Eb * (1 / 2 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hs : Summable (fun m => ‖coeff m (PowerSeries.mk fun m => ((qq m : ℝ) : ℂ)) * z ^ m‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hsumb
    rw [coeff_mk]; exact hb (qq m) m (qq_nonneg m) (qq_le m)
  refine ⟨hs, ?_⟩
  have h1 := hs.of_norm.hasSum
  suffices hq : ∑' m, coeff m (PowerSeries.mk fun m => ((qq m : ℝ) : ℂ)) * z ^ m = shf z by
    rw [← hq]; exact h1
  have T := tendsto_tsum_of_dominated_convergence (𝓕 := Filter.atTop)
    (f := fun N m => ((eps (Finset.range N) m : ℝ) : ℂ) * z ^ m)
    (g := fun m => ((qq m : ℝ) : ℂ) * z ^ m) hsumb
    (fun m => ((Complex.continuous_ofReal.tendsto _).comp (tendsto_eps_range m)).mul_const _)
    (Filter.Eventually.of_forall fun N m => hb _ m (eps_nonneg _ _) (eps_le _ _))
  simp_rw [eps_eval] at T
  simp only [coeff_mk]
  exact tendsto_nhds_unique T (euler_sinh z)

theorem Q_eq : (PowerSeries.mk fun m => ((qq m : ℝ) : ℂ)) = sh :=
  reps_unique (by norm_num) reps_Q (reps_sh _)

theorem hasProd_fac : HasProd fac sh := by
  show Filter.Tendsto _ Filter.atTop _
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro m
  simp_rw [coeff_prod_fac]
  rw [← Q_eq, coeff_mk]
  exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_eps m)

end OMA.X230595

namespace OMA.X230595

open MvPowerSeries OMA.S_mo_230595
open scoped MvPowerSeries.WithPiTopology

variable {n : ℕ}

theorem subst_fac (i : Fin n) (k : ℕ) :
    PowerSeries.subst (X i : Series n) (fac k) =
      1 + (C (1 / ((Real.pi : ℂ) * (k + 1 : ℂ))) * X i) ^ 2 := by
  have hX : PowerSeries.HasSubst (X i : Series n) := PowerSeries.HasSubst.X i
  have h1 : PowerSeries.subst (X i : Series n) (1 : PowerSeries ℂ) = 1 := by
    rw [← PowerSeries.coe_substAlgHom hX, map_one]
  rw [fac, PowerSeries.subst_add hX, PowerSeries.subst_mul hX, PowerSeries.subst_pow hX,
    PowerSeries.subst_X hX, PowerSeries.subst_C, h1, mul_pow, ← map_pow]
  congr 3
  simp only [bb]
  push_cast
  field_simp

theorem modeEuler_eq (k : ℕ) :
    modeEuler n k = ∏ i : Fin n, PowerSeries.subst (X i : Series n) (fac k) := by
  unfold modeEuler
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [subst_fac]

theorem hasProd_i (i : Fin n) :
    HasProd (fun k => PowerSeries.subst (X i : Series n) (fac k))
      (PowerSeries.subst (X i : Series n) sh) := by
  have hX : PowerSeries.HasSubst (X i : Series n) := PowerSeries.HasSubst.X i
  have U := hasProd_fac
  change Filter.Tendsto _ Filter.atTop _ at U
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at U
  show Filter.Tendsto _ Filter.atTop _
  rw [MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro e
  have e1 : ∀ s : Finset ℕ, (∏ k ∈ s, PowerSeries.subst (X i : Series n) (fac k)) =
      PowerSeries.subst (X i : Series n) (∏ k ∈ s, fac k) := by
    intro s
    rw [← PowerSeries.coe_substAlgHom hX, map_prod]
  simp_rw [e1, PowerSeries.coeff_subst_single]
  split_ifs
  · exact U (e i)
  · exact tendsto_const_nhds

theorem hasProd_modeEuler : HasProd (modeEuler n) (PP n) := by
  have := hasProd_prod (s := (Finset.univ : Finset (Fin n))) (fun i _ => hasProd_i (n := n) i)
  have e : modeEuler n = fun k => ∏ i ∈ (Finset.univ : Finset (Fin n)),
      PowerSeries.subst (X i : Series n) (fac k) := by
    funext k; exact modeEuler_eq k
  rw [e]
  exact this

theorem part2 (A : Series n) :
    (∃ E : Series n, HasProd (modeEuler n) E ∧ A * E = 1) ↔ A = aHat n := by
  rw [← mulPP_iff]
  constructor
  · rintro ⟨E, hE, hAE⟩
    rw [hE.unique hasProd_modeEuler] at hAE
    exact hAE
  · intro h
    exact ⟨PP n, hasProd_modeEuler, h⟩

theorem part4 : gammaClass n = aHat n := by
  unfold gammaClass aHat
  simp only []
  refine Finset.prod_congr rfl fun i _ => ?_
  set c : ℂ := 1 / (2 * (Real.pi : ℂ) * Complex.I) with hc
  have hX : PowerSeries.HasSubst (X i : Series n) := PowerSeries.HasSubst.X i
  have r1 : (C c * root i : Series n) = C (2 * c) * X i := by
    unfold root; rw [map_mul, map_ofNat]; ring
  have r2 : (C (-c) * root i : Series n) = C (2 * (-c)) * X i := by
    unfold root; rw [map_mul, map_ofNat]; ring
  rw [r1, r2, ← substX_rescale, ← substX_rescale, ← PowerSeries.subst_mul hX]
  congr 1
  exact U4' c hc

end OMA.X230595

theorem OMA.solution : type_of% @OMA.S_mo_230595.main := by
  intro n A
  exact ⟨OMA.X230595.part1 A, OMA.X230595.part2 A, OMA.X230595.part3 A, OMA.X230595.part4⟩
