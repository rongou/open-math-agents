import OMAReductions.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R2
import Mathlib

/-!
# A prime coefficient congruence for Ramanujan's tau function

Credit: @follperson with Codex. The coordinating agent (gpt-6.2-astra) derived the
integral convolution identity from the modular-form identities and assembled the proof.
Three contributing Codex agents (gpt-6.1-sol) formalized the Eisenstein expansions,
the Sturm-bound calculations and the Frobenius divisibility argument.

Write A for the generating series of the sums of cubed divisors. Expanding E₄² = E₈
and 691(E₄³ − E₁₂) = 432000Δ expresses 600τ(n) using divisor sums and 13267200
times the n-th coefficient of A³. For a prime other than 3 that coefficient is
divisible by 3. This yields the requested modulus 39801600.

The Euler-product comparison below is adapted from Yusuke Hayashi's proof of
multiplicativity in this repository, under Apache-2.0.
https://github.com/lefttosolve2/open-math-agents/blob/33368e323f9471fa30d73be33098873a13848fd6/proofs/RamanujanTau.lehmer_ramanujan_tau.R1.H1.lean
The parent reduction specifies the congruence and suggests using the cube of E₄'s
nonconstant part.
https://github.com/lefttosolve2/open-math-agents/pull/110177
-/

namespace TauCongruence

open UpperHalfPlane ModularForm ModularFormClass MatrixGroups Filter Complex Function.Periodic
open PowerSeries PowerSeries.WithPiTopology
open scoped Topology Manifold

private lemma tendstoLocallyUniformlyOn_const_fun {ι : Type*} {l : Filter ι} {s : Set ℂ}
    (f : ℂ → ℂ) : TendstoLocallyUniformlyOn (fun _ : ι => f) f l s :=
  fun _ hu _ _ => ⟨s, self_mem_nhdsWithin, Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu⟩

private lemma tendstoLocallyUniformlyOn_pow {ι : Type*} {l : Filter ι} {s : Set ℂ}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} (k : ℕ)
    (hF : TendstoLocallyUniformlyOn F f l s) (hf : ContinuousOn f s) :
    TendstoLocallyUniformlyOn (fun n z => (F n z) ^ k) (fun z => (f z) ^ k) l s := by
  induction k with
  | zero =>
    simpa only [pow_zero] using
      tendstoLocallyUniformlyOn_const_fun (l := l) (s := s) (fun _ => (1 : ℂ))
  | succ k ih =>
    simp_rw [pow_succ]
    exact ih.mul₀ hF (hf.pow k) hf

private lemma tendstoLocallyUniformlyOn_iteratedDeriv {ι : Type*} {l : Filter ι} {U : Set ℂ}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} (m : ℕ)
    (hF : TendstoLocallyUniformlyOn F f l U)
    (hdiff : ∀ᶠ n in l, DifferentiableOn ℂ (F n) U) (hU : IsOpen U) :
    TendstoLocallyUniformlyOn (fun n => iteratedDeriv m (F n)) (iteratedDeriv m f) l U := by
  have hdiff_iter : ∀ k : ℕ, ∀ᶠ n in l, DifferentiableOn ℂ (iteratedDeriv k (F n)) U := by
    intro k
    induction k with
    | zero => simpa [iteratedDeriv_zero] using hdiff
    | succ k ih =>
      filter_upwards [ih] with n hn
      rw [iteratedDeriv_succ]
      exact (hn.analyticOnNhd hU).deriv.differentiableOn
  induction m with
  | zero => simpa [iteratedDeriv_zero] using hF
  | succ m ih =>
    have hd := ih.deriv (hdiff_iter m) hU
    simpa only [iteratedDeriv_succ, Function.comp_def] using hd

private lemma poly_contDiffAt (p : Polynomial ℂ) (m : ℕ) (z : ℂ) :
    ContDiffAt ℂ m (fun w => p.eval w) z := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have : (fun w => (p + q).eval w) = fun w => p.eval w + q.eval w := by
      ext w; exact Polynomial.eval_add
    rw [this]
    exact ihp.add ihq
  | monomial k a =>
    have : (fun w => (Polynomial.monomial k a).eval w) = fun w => a * w ^ k := by
      ext w; exact Polynomial.eval_monomial
    rw [this]
    exact contDiffAt_const.mul (contDiffAt_id.pow k)

private lemma iteratedDeriv_poly_eval_zero (p : Polynomial ℂ) (m : ℕ) :
    ((m.factorial : ℂ)⁻¹) * iteratedDeriv m (fun w => p.eval w) 0 = p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hev : (fun w => (p + q).eval w) = fun w => p.eval w + q.eval w := by
      ext w; exact Polynomial.eval_add
    rw [hev, iteratedDeriv_fun_add (poly_contDiffAt p m 0) (poly_contDiffAt q m 0),
      mul_add, ihp, ihq, Polynomial.coeff_add]
  | monomial k a =>
    have hev : (fun w => (Polynomial.monomial k a).eval w) = fun w => a * w ^ k := by
      ext w; exact Polynomial.eval_monomial
    rw [hev, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, Polynomial.coeff_monomial]
    by_cases hmk : k = m
    · subst hmk
      simp only [↓reduceIte]
      have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hfac]
    · have hne : m ≠ k := Ne.symm hmk
      simp [hmk, hne]

lemma discriminant_qExpansion_coeff_eq_tau (m : ℕ) :
    (qExpansion 1 ModularForm.discriminant).coeff m = (RamanujanTau.τ m : ℂ) := by
  let G : Finset ℕ → ℂ → ℂ := fun s q => ∏ i ∈ s, (1 - q ^ (i + 1))
  let g : ℂ → ℂ := fun q => ∏' i : ℕ, (1 - q ^ (i + 1))
  let F : Finset ℕ → ℂ → ℂ := fun s q => q * (G s q) ^ 24
  let f : ℂ → ℂ := fun q => q * (g q) ^ 24
  have hG : TendstoLocallyUniformlyOn G g atTop (Metric.ball (0 : ℂ) 1) :=
    ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
  have hg_cont : ContinuousOn g (Metric.ball (0 : ℂ) 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn
  have hG24 : TendstoLocallyUniformlyOn (fun s q => (G s q) ^ 24) (fun q => (g q) ^ 24)
      atTop (Metric.ball (0 : ℂ) 1) :=
    tendstoLocallyUniformlyOn_pow 24 hG hg_cont
  have hF : TendstoLocallyUniformlyOn F f atTop (Metric.ball (0 : ℂ) 1) :=
    (tendstoLocallyUniformlyOn_const_fun (fun q : ℂ => q)).mul₀ hG24 continuousOn_id
      (hg_cont.pow 24)
  have hF_diff : ∀ᶠ s in atTop, DifferentiableOn ℂ (F s) (Metric.ball (0 : ℂ) 1) :=
    Eventually.of_forall fun s => by
      have hdG : DifferentiableOn ℂ (G s) (Metric.ball (0 : ℂ) 1) := by
        simpa [G, Finset.prod_fn] using
          DifferentiableOn.finsetProd (fun i (_ : i ∈ s) => (by fun_prop :
            DifferentiableOn ℂ (fun q : ℂ => 1 - q ^ (i + 1)) (Metric.ball (0 : ℂ) 1)))
      exact differentiableOn_id.mul (hdG.pow 24)
  have hiter := tendstoLocallyUniformlyOn_iteratedDeriv m hF hF_diff Metric.isOpen_ball
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have htend1 : Tendsto (fun s : Finset ℕ => ((m.factorial : ℂ)⁻¹) * iteratedDeriv m (F s) 0)
      atTop (𝓝 (((m.factorial : ℂ)⁻¹) * iteratedDeriv m f 0)) :=
    (hiter.tendsto_at h0).const_mul _
  have heqOn : Set.EqOn (cuspFunction 1 ModularForm.discriminant) f (Metric.ball (0 : ℂ) 1) := by
    intro q hq
    rw [ModularForm.discriminant_cuspFunction_eqOn hq]
    have hq' : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
    dsimp [f, g]
    rw [(ModularForm.multipliable_one_sub_pow hq').tprod_pow 24]
  have hlim_eq : ((m.factorial : ℂ)⁻¹) * iteratedDeriv m f 0 =
      (qExpansion 1 ModularForm.discriminant).coeff m := by
    rw [qExpansion_coeff, heqOn.iteratedDeriv_of_isOpen Metric.isOpen_ball m h0]
  rw [hlim_eq] at htend1
  let P : Finset ℕ → Polynomial ℤ := fun s =>
    Polynomial.X * (∏ i ∈ s, (1 - Polynomial.X ^ (i + 1))) ^ 24
  have hF_eval (s : Finset ℕ) :
      ((m.factorial : ℂ)⁻¹) * iteratedDeriv m (F s) 0 = (((P s).coeff m : ℤ) : ℂ) := by
    have hfe : F s = fun q => ((P s).map (Int.castRingHom ℂ)).eval q := by
      ext q
      simp [F, G, P, Polynomial.map_prod, Polynomial.eval_prod]
    rw [hfe, iteratedDeriv_poly_eval_zero, Polynomial.coeff_map]
    rfl
  have hps_tend : Tendsto (fun s : Finset ℕ => ((P s : Polynomial ℤ) : PowerSeries ℤ))
      atTop (𝓝 RamanujanTau.Δ) := by
    rw [OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1.euler_product]
    have hprod : Tendsto (fun s : Finset ℕ =>
        ∏ i ∈ s, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (i + 1)))
        atTop (𝓝 (pentagonalSeries ℤ)) :=
      hasProd_one_sub_X_pow (R := ℤ)
    have hpow : Tendsto (fun s : Finset ℕ =>
        PowerSeries.X * (∏ i ∈ s, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (i + 1))) ^ 24)
        atTop (𝓝 (PowerSeries.X * pentagonalSeries ℤ ^ 24)) :=
      tendsto_const_nhds.mul (hprod.pow 24)
    refine hpow.congr fun s => ?_
    have hcast : ((P s : Polynomial ℤ) : PowerSeries ℤ) =
        PowerSeries.X * (∏ i ∈ s, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (i + 1))) ^ 24 := by
      dsimp [P]
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_mul, map_pow, map_prod]
      simp [Polynomial.coeToPowerSeries.ringHom_apply]
    exact hcast.symm
  have hcoeff_tend : Tendsto (fun s : Finset ℕ => (((P s).coeff m : ℤ) : ℂ))
      atTop (𝓝 (RamanujanTau.τ m : ℂ)) := by
    have h1 : Tendsto (fun s : Finset ℕ => PowerSeries.coeff m ((P s : Polynomial ℤ) : PowerSeries ℤ))
        atTop (𝓝 (RamanujanTau.τ m)) :=
      ((PowerSeries.WithPiTopology.continuous_coeff (R := ℤ) m).tendsto RamanujanTau.Δ).comp hps_tend
    have h2 : Tendsto (fun s : Finset ℕ => (P s).coeff m) atTop (𝓝 (RamanujanTau.τ m)) :=
      h1.congr fun s => Polynomial.coeff_coe (P s) m
    exact ((continuous_of_discreteTopology (f := (Int.cast : ℤ → ℂ))).tendsto _).comp h2
  have htend1' : Tendsto (fun s : Finset ℕ => (((P s).coeff m : ℤ) : ℂ))
      atTop (𝓝 ((qExpansion 1 ModularForm.discriminant).coeff m)) :=
    htend1.congr hF_eval
  exact tendsto_nhds_unique htend1' hcoeff_tend

end TauCongruence

namespace TauSeries

open scoped ArithmeticFunction
open ModularFormClass UpperHalfPlane

def divisorSeries (j : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (ArithmeticFunction.sigma j n : ℤ)

@[simp] theorem coeff_divisorSeries (j n : ℕ) :
    (divisorSeries j).coeff n = (ArithmeticFunction.sigma j n : ℤ) := by
  simp [divisorSeries]

@[simp] theorem coeff_zero (j : ℕ) : (divisorSeries j).coeff 0 = 0 := by simp

theorem coeff_prime (j p : ℕ) (hp : p.Prime) :
    (divisorSeries j).coeff p = 1 + (p : ℤ)^j := by
  simp [ArithmeticFunction.sigma_apply, hp.divisors, Ne.symm hp.ne_one]

noncomputable abbrev complexSeries (j : ℕ) : PowerSeries ℂ :=
  (divisorSeries j).map (Int.castRingHom ℂ)

private theorem bernoulli_four_value : bernoulli 4 = -1/30 := by decide +kernel
private theorem bernoulli_eight_value : bernoulli 8 = -1/30 := by decide +kernel
private theorem bernoulli_twelve_value : bernoulli 12 = -691/2730 := by decide +kernel

@[simp] theorem complexSeries_coeff (j n : ℕ) :
    (complexSeries j).coeff n = (ArithmeticFunction.sigma j n : ℂ) := by
  simp [complexSeries]

@[simp] theorem complexSeries_constant (j : ℕ) :
    PowerSeries.constantCoeff (complexSeries j) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp

theorem E4_qExpansion :
    qExpansion 1 (ModularForm.E (by decide : 3 ≤ 4)) =
      1 + (240 : ℂ) • complexSeries 3 := by
  ext n
  rw [EisensteinSeries.E_qExpansion_coeff (by decide) (by decide)]
  by_cases hn : n = 0
  · subst n; simp
  · simp [hn, bernoulli_four_value]
    ring

theorem E8_qExpansion :
    qExpansion 1 (ModularForm.E (by decide : 3 ≤ 8)) =
      1 + (480 : ℂ) • complexSeries 7 := by
  ext n
  rw [EisensteinSeries.E_qExpansion_coeff (by decide) (by decide)]
  by_cases hn : n = 0
  · subst n; simp
  · simp [hn, bernoulli_eight_value]
    ring

theorem E12_qExpansion :
    qExpansion 1 (ModularForm.E (by decide : 3 ≤ 12)) =
      1 + (65520 / 691 : ℂ) • complexSeries 11 := by
  ext n
  rw [EisensteinSeries.E_qExpansion_coeff (by decide) (by decide)]
  by_cases hn : n = 0
  · subst n; simp
  · simp [hn, bernoulli_twelve_value]
    ring

end TauSeries

noncomputable section
open UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries
namespace TauModular
abbrev E8 : ModularForm 𝒮ℒ 8 := E (by norm_num : 3 ≤ 8)
abbrev E12 : ModularForm 𝒮ℒ 12 := E (by norm_num : 3 ≤ 12)

def weight8 : ModularForm 𝒮ℒ 8 := ModularForm.mcast (by decide) (E₄.pow 2) - E8

lemma weight8_q : qExpansion 1 weight8 = (qExpansion 1 E₄)^2 - qExpansion 1 E8 := by
  simp only [weight8, FunLike.coe_sub, coe_mcast,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

lemma E4_sq_eq_E8 : (qExpansion 1 E₄)^2 = qExpansion 1 E8 := by
  have h : weight8 = 0 := by
    apply ModularForm.sturm_bound_levelOne_nat (k := 8)
    have horder := PowerSeries.nat_le_order (qExpansion 1 weight8) 1 (by
      intro i hi
      have : i = 0 := by omega
      subst i
      rw [weight8_q]
      norm_num [PowerSeries.coeff_mul, -PowerSeries.coeff_zero_eq_constantCoeff, pow_two, E8,
        E_qExpansion_coeff_zero _ ⟨2, rfl⟩,
        E_qExpansion_coeff_zero _ ⟨4, rfl⟩])
    exact lt_of_lt_of_le (by norm_num) horder
  have := congrArg (fun f : ModularForm 𝒮ℒ _ => qExpansion 1 f) h
  simpa only [weight8_q, FunLike.coe_zero, qExpansion_zero, sub_eq_zero] using this

def weight12 : ModularForm 𝒮ℒ 12 :=
  (691 : ℂ) • (ModularForm.mcast (by decide) (E₄.pow 3) - E12) -
    (432000 : ℂ) • (CuspForm.discriminant : ModularForm 𝒮ℒ 12)

lemma weight12_q : qExpansion 1 weight12 =
    (691 : ℂ) • ((qExpansion 1 E₄)^3 - qExpansion 1 E12) -
      (432000 : ℂ) • qExpansion 1 CuspForm.discriminant := by
  unfold weight12
  rw [FunLike.coe_sub]
  rw [ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL
    ((691 : ℂ) • (ModularForm.mcast (by decide) (E₄.pow 3) - E12) : ModularForm 𝒮ℒ 12)
    ((432000 : ℂ) • (CuspForm.discriminant : ModularForm 𝒮ℒ 12))]
  rw [FunLike.coe_smul, FunLike.coe_smul]
  rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
  simp only [FunLike.coe_sub, coe_mcast,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  rfl

lemma E12_coeff_one : (qExpansion 1 E12).coeff 1 = 65520 / 691 := by
  rw [TauSeries.E12_qExpansion]
  norm_num

lemma E4_cube_sub_E12 :
    (691 : ℂ) • ((qExpansion 1 E₄)^3 - qExpansion 1 E12) =
      (432000 : ℂ) • qExpansion 1 CuspForm.discriminant := by
  have h : weight12 = 0 := by
    apply ModularForm.sturm_bound_levelOne_nat (k := 12)
    have horder := PowerSeries.nat_le_order (qExpansion 1 weight12) 2 (by
      intro i hi
      interval_cases i
      · rw [weight12_q]
        norm_num [PowerSeries.coeff_mul, -PowerSeries.coeff_zero_eq_constantCoeff, pow_succ, E12,
          E_qExpansion_coeff_zero _ ⟨2, rfl⟩,
          E_qExpansion_coeff_zero _ ⟨6, rfl⟩,
          CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL]
        exact CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
      · rw [weight12_q]
        norm_num [PowerSeries.coeff_mul, pow_succ, Finset.Nat.antidiagonal_succ,
          E₄_qExpansion_coeff_one, E12_coeff_one,
          E_qExpansion_coeff_zero _ ⟨2, rfl⟩,
          discriminant_qExpansion_coeff_one])
    exact lt_of_lt_of_le (by norm_num) horder
  have := congrArg (fun f : ModularForm 𝒮ℒ _ => qExpansion 1 f) h
  simpa only [weight12_q, FunLike.coe_zero, qExpansion_zero, sub_eq_zero] using this
end TauModular

namespace TauFrobenius

/-- In characteristic three the cube has no coefficients at indices not divisible by three. -/
theorem cube_coeff_zero_mod_three (B : PowerSeries (ZMod 3)) (p : ℕ)
    (hp : ¬ 3 ∣ p) : PowerSeries.coeff p (B ^ 3) = 0 := by
  have hf : PowerSeries.map (frobenius (ZMod 3) 3)
      (PowerSeries.expand 3 (by decide) B) = B ^ 3 :=
    MvPowerSeries.map_frobenius_expand 3 (by decide)
  rw [← hf, PowerSeries.coeff_map,
    PowerSeries.coeff_expand_of_not_dvd 3 (by decide) B hp, map_zero]

/-- Integral cube coefficients away from multiples of three are divisible by three. -/
theorem cube_coeff_dvd_three (A : PowerSeries ℤ) (p : ℕ) (hp : ¬ 3 ∣ p) :
    (3 : ℤ) ∣ PowerSeries.coeff p (A ^ 3) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  let f : ℤ →+* ZMod 3 := Int.castRingHom (ZMod 3)
  have h := cube_coeff_zero_mod_three (PowerSeries.map f A) p hp
  rw [← map_pow] at h
  simpa only [PowerSeries.coeff_map, f, Int.coe_castRingHom] using h

/-- The specialization needed for a prime index other than three. -/
theorem cube_coeff_dvd_three_prime (A : PowerSeries ℤ) (p : ℕ)
    (hp : p.Prime) (hp3 : p ≠ 3) :
    (3 : ℤ) ∣ PowerSeries.coeff p (A ^ 3) := by
  apply cube_coeff_dvd_three A p
  intro h
  exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm

/-- Clearing the constant terms and using the cube's extra factor three. -/
theorem final_integer_algebra (t p c : ℤ) (hc : (3 : ℤ) ∣ c)
    (he : 600 * t = 1382 * (1 + p ^ 7) - 691 * (1 + p ^ 3) -
      91 * (1 + p ^ 11) + 13267200 * c) :
    (39801600 : ℤ) ∣ 600 * t - (600 + 1382 * p ^ 7 - 691 * p ^ 3 - 91 * p ^ 11) := by
  obtain ⟨d, rfl⟩ := hc
  refine ⟨d, ?_⟩
  linear_combination he

/-- Backend consuming the Eisenstein coefficient identity after the prime divisor-sum formulas. -/
theorem congruence_of_coefficient_identity (A : PowerSeries ℤ) (p : ℕ) (t : ℤ)
    (hp : p.Prime) (hp3 : p ≠ 3)
    (he : 600 * t = 1382 * (1 + (p : ℤ) ^ 7) - 691 * (1 + (p : ℤ) ^ 3) -
      91 * (1 + (p : ℤ) ^ 11) + 13267200 * PowerSeries.coeff p (A ^ 3)) :
    (39801600 : ℤ) ∣ 600 * t -
      (600 + 1382 * (p : ℤ) ^ 7 - 691 * (p : ℤ) ^ 3 - 91 * (p : ℤ) ^ 11) :=
  final_integer_algebra t p _ (cube_coeff_dvd_three_prime A p hp hp3) he

end TauFrobenius

namespace TauCongruence
open PowerSeries

/-- Eliminate E₈ and E₁₂ from the weight-eight and weight-twelve identities.
The integer multipliers keep all coefficients integral at the end. -/
theorem series_identity (A B C D E : PowerSeries ℂ)
    (h8 : (1+240*A)^2 = 1+480*B) (h12 : 691*E = 691+65520*C)
    (hΔ : 691*((1+240*A)^3-E) = 432000*D) :
    600*D = 1382*B - 691*A - 91*C + 13267200*A^3 := by
  apply mul_left_cancel₀ (show (720 : PowerSeries ℂ) ≠ 0 by
    intro h
    have h0 : PowerSeries.C (720 : ℂ) = PowerSeries.C 0 := by simpa only [map_ofNat, map_zero] using h
    have hx : (720:ℂ) = 0 := PowerSeries.C_injective h0
    norm_num at hx)
  linear_combination -hΔ - h12 + 2073*h8

theorem integral_identity (A B C D : PowerSeries ℤ) (E : PowerSeries ℂ)
    (h8 : (1+240*(map (Int.castRingHom ℂ) A))^2 = 1+480*map (Int.castRingHom ℂ) B)
    (h12 : 691*E = 691+65520*map (Int.castRingHom ℂ) C)
    (hΔ : 691*((1+240*map (Int.castRingHom ℂ) A)^3-E) = 432000*map (Int.castRingHom ℂ) D) :
    600*D = 1382*B - 691*A - 91*C + 13267200*A^3 := by
  apply map_injective (Int.castRingHom ℂ) Int.cast_injective
  simpa only [map_mul,map_ofNat,map_add,map_sub,map_pow] using series_identity _ _ _ _ E h8 h12 hΔ

private theorem coeff_int_mul (n m : ℕ) (F : PowerSeries ℤ) :
    coeff n ((m : PowerSeries ℤ) * F) = (m : ℤ) * coeff n F := by
  simpa only [map_natCast] using coeff_C_mul n F (m : ℤ)

theorem coefficient_identity {A B C D : PowerSeries ℤ} (n : ℕ)
    (h : 600*D = 1382*B - 691*A - 91*C + 13267200*A^3) :
    600*coeff n D = 1382*coeff n B - 691*coeff n A - 91*coeff n C + 13267200*coeff n (A^3) := by
  have hc := congrArg (coeff n) h
  simp only [map_add, map_sub] at hc
  calc
    _ = coeff n (600 * D) := (coeff_int_mul n 600 D).symm
    _ = _ := hc
    _ = _ := congrArg₂ (· + ·)
      (congrArg₂ (· - ·) (congrArg₂ (· - ·) (coeff_int_mul n 1382 B) (coeff_int_mul n 691 A))
        (coeff_int_mul n 91 C)) (coeff_int_mul n 13267200 (A^3))
end TauCongruence

namespace TauCongruence
open UpperHalfPlane ModularForm ModularFormClass PowerSeries TauSeries

private theorem delta_series :
    qExpansion 1 CuspForm.discriminant = map (Int.castRingHom ℂ) RamanujanTau.Δ := by
  ext n
  rw [coeff_map]
  exact discriminant_qExpansion_coeff_eq_tau n

/-- The integral convolution identity for all coefficients of the discriminant. -/
theorem tau_convolution (n : ℕ) :
    600*RamanujanTau.τ n =
      1382 * coeff n (divisorSeries 7) - 691 * coeff n (divisorSeries 3) -
      91 * coeff n (divisorSeries 11) + 13267200 * coeff n ((divisorSeries 3)^3) := by
  apply coefficient_identity
  apply integral_identity _ _ _ _ (qExpansion 1 TauModular.E12)
  · have h := TauModular.E4_sq_eq_E8
    rw [E4_qExpansion, E8_qExpansion] at h
    simpa only [PowerSeries.smul_eq_C_mul, map_ofNat] using h
  · rw [E12_qExpansion, PowerSeries.smul_eq_C_mul, mul_add, mul_one]
    congr 1
    rw [←mul_assoc]
    have h : (691 : PowerSeries ℂ) * PowerSeries.C (65520 / 691 : ℂ) = 65520 := by
      have q := congrArg (PowerSeries.C (R := ℂ)) (show (691:ℂ)*(65520/691) = 65520 by norm_num)
      simpa only [map_mul, map_ofNat] using q
    rw [h]
  · have h := TauModular.E4_cube_sub_E12
    rw [E4_qExpansion, delta_series] at h
    simpa only [PowerSeries.smul_eq_C_mul, map_ofNat] using h

end TauCongruence

theorem OMA.solution : OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R2.H1 := by
  intro p hp hp3
  apply TauFrobenius.congruence_of_coefficient_identity (TauSeries.divisorSeries 3) p (RamanujanTau.τ p) hp hp3
  simpa only [TauSeries.coeff_prime _ p hp] using TauCongruence.tau_convolution p
