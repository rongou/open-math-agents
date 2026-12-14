import OMAStatements.S_mo_336109

/-
Crux: For every polynomial p in the two indeterminates X and Y over ℂ,
every nonzero a : ℂ, and every sequence u : ℕ → ℂ tending to zero in the
punctured neighborhood filter, if p(u n, exp(a * u n)) = 0 for every n : ℕ,
then p = 0.
-/

open Filter Set
open scoped Topology Polynomial

namespace OMA.Fricke336109

private lemma eval_eval (p : Polynomial (Polynomial ℂ)) (t w : ℂ) :
    (p.eval (Polynomial.C w)).eval t = p.eval₂ (Polynomial.evalRingHom t) w := by
  change Polynomial.evalRingHom t (p.eval₂ (RingHom.id _) (Polynomial.C w)) = _
  rw [Polynomial.hom_eval₂]
  simp

private lemma analytic_eval_exp (p : Polynomial (Polynomial ℂ)) (a z : ℂ) :
    AnalyticAt ℂ (fun t => p.eval₂ (Polynomial.evalRingHom t) (Complex.exp (a * t))) z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval₂_add, Pi.add_def] using hp.add hq
  | monomial n b =>
    simp only [Polynomial.eval₂_monomial]
    have hb : AnalyticAt ℂ (fun t => b.eval t) z := by
      induction b using Polynomial.induction_on' with
      | add p q hp hq => simpa only [Polynomial.eval_add, Pi.add_def] using hp.add hq
      | monomial n a =>
        have hid : AnalyticAt ℂ (fun t : ℂ => t) z := analyticAt_id
        simpa only [Polynomial.eval_monomial, Pi.mul_def, Pi.pow_def] using
          (analyticAt_const (v := a)).mul (hid.pow n)
    change AnalyticAt ℂ (fun t => b.eval t * Complex.exp (a * t) ^ n) z
    have hm : AnalyticAt ℂ (fun t => a * t) z := by
      simpa only [Pi.mul_def, id_eq] using
        (analyticAt_const (v := a)).mul (analyticAt_id (z := z))
    simpa only [Pi.mul_def, Pi.pow_def, Function.comp_def] using hb.mul (hm.cexp.pow n)

private lemma polynomial_exp_separation (p : Polynomial (Polynomial ℂ)) (a : ℂ) (ha : a ≠ 0)
    (u : ℕ → ℂ)
    (hu : Tendsto u atTop (𝓝[≠] 0))
    (hp : ∀ n, (p.eval (Polynomial.C (Complex.exp (a * u n)))).eval (u n) = 0) :
    p = 0 := by
  have hfun : (fun t : ℂ => (p.eval (Polynomial.C (Complex.exp (a * t)))).eval t) =
      fun _ => 0 := by
    apply AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0) _ analyticOnNhd_const
      (hu.frequently (Frequently.of_forall hp))
    intro z hz
    simpa only [eval_eval] using analytic_eval_exp p a z
  have heval (t : ℂ) : p.eval (Polynomial.C (Complex.exp (a * t))) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    let c : ℂ := 2 * Real.pi * Complex.I / a
    have hc : c ≠ 0 := by
      dsimp [c]
      exact div_ne_zero
        (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero) ha
    have hinj : Function.Injective (fun n : ℕ => t + (n : ℂ) * c) := by
      intro m n h
      exact Nat.cast_injective (R := ℂ) ((mul_left_inj' hc).mp (add_left_cancel h))
    apply (Set.infinite_range_of_injective hinj).mono
    rintro _ ⟨n, rfl⟩
    have hper : Complex.exp (a * (t + (n : ℂ) * c)) = Complex.exp (a * t) := by
      have hc' : a * c = 2 * Real.pi * Complex.I := by
        dsimp [c]
        field_simp
      rw [mul_add, mul_left_comm a, hc', Complex.exp_add, Complex.exp_nat_mul,
        Complex.exp_two_pi_mul_I, one_pow, mul_one]
    have h := congr_fun hfun (t + (n : ℂ) * c)
    rw [hper] at h
    exact h
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hinj : Function.Injective (fun n : ℕ => Polynomial.C (Complex.exp (n : ℂ))) := by
    intro m n h
    have h' := Polynomial.C_injective h
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_exp,
      ← Complex.ofReal_exp] at h'
    exact Nat.cast_injective (R := ℝ) (Real.exp_injective (Complex.ofReal_injective h'))
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨n, rfl⟩
  change p.eval (Polynomial.C (Complex.exp (n : ℂ))) = 0
  have h : a * ((n : ℂ) / a) = n := by field_simp
  simpa only [h] using heval ((n : ℂ) / a)

private lemma polynomial_exp_inv_separation (p : Polynomial (Polynomial ℂ))
    (a z : ℂ) (ha : a ≠ 0) (hz : ∀ n : ℕ, z + (n : ℂ) ≠ 0)
    (hp : ∀ n : ℕ, p.evalEval (Complex.exp (a / (z + n))) (z + n) = 0) : p = 0 := by
  have ht : Tendsto (fun n : ℕ => (z + (n : ℂ))⁻¹) atTop (𝓝[≠] 0) := by
    apply Filter.tendsto_inv₀_cobounded'.comp
    apply tendsto_norm_atTop_iff_cobounded.mp
    refine tendsto_atTop_mono (fun n => ?_)
      (tendsto_atTop_add_const_left atTop z.re (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa using Complex.re_le_norm (z + (n : ℂ))
  have hs : Polynomial.Bivariate.swap p.reverse = 0 := by
    refine polynomial_exp_separation _ a ha _ ht fun n => ?_
    have hswap := Polynomial.Bivariate.aevalAeval_swap ((z + (n : ℂ))⁻¹)
      (Complex.exp (a * (z + (n : ℂ))⁻¹)) p.reverse
    rw [show a * (z + (n : ℂ))⁻¹ = a / (z + (n : ℂ)) by rfl] at hswap ⊢
    simp only [Polynomial.coe_aevalAeval_eq_evalEval] at hswap
    change (Polynomial.Bivariate.swap p.reverse).evalEval _ _ = 0
    rw [hswap, ← Polynomial.eval₂_evalRingHom]
    letI := invertibleOfNonzero (hz n)
    rw [← invOf_eq_inv, Polynomial.eval₂_reverse_eq_zero_iff, Polynomial.eval₂_evalRingHom]
    exact hp n
  exact Polynomial.reverse_eq_zero.mp (Polynomial.Bivariate.swap.map_eq_zero_iff.mp hs)

end OMA.Fricke336109

open scoped BigOperators MatrixGroups

open Filter Set
open scoped Topology Polynomial BigOperators
open OMA.S_mo_336109

namespace OMA.Fricke336109

private def convergesAt (x : ℂ) : Subalgebra ℂ (PowerSeries ℂ) where
  carrier := {f | Summable fun n => ‖f.coeff n * x ^ n‖}
  zero_mem' := by simp
  one_mem' := by
    refine ((hasSum_ite_eq (0 : ℕ) ‖(1 : ℂ)‖).summable).congr fun n => ?_
    by_cases hn : n = 0 <;> simp [PowerSeries.coeff_one, hn]
  add_mem' := by
    intro f g hf hg
    exact (hf.add hg).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
      simp only [map_add, add_mul, Set.mem_setOf_eq]
      exact norm_add_le _ _
  mul_mem' := by
    intro f g hf hg
    apply (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).congr
    intro n
    congr 1
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hij, pow_add]
    ring
  algebraMap_mem' := by
    intro a
    refine ((hasSum_ite_eq (0 : ℕ) ‖a‖).summable).congr fun n => ?_
    by_cases hn : n = 0 <;> simp [PowerSeries.algebraMap_apply, PowerSeries.coeff_C, hn]

private noncomputable def evalConverges (x : ℂ) : convergesAt x →ₐ[ℂ] ℂ where
  toFun f := ∑' n, f.val.coeff n * x ^ n
  map_one' := by
    change (∑' n : ℕ, (1 : PowerSeries ℂ).coeff n * x ^ n) = 1
    refine (tsum_congr fun n => ?_).trans (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).tsum_eq
    by_cases hn : n = 0 <;> simp [PowerSeries.coeff_one, hn]
  map_zero' := by simp
  map_add' f g := by
    change (∑' n : ℕ, (f.val + g.val).coeff n * x ^ n) = _
    simp_rw [map_add, add_mul]
    exact (f.property.of_norm).tsum_add (g.property.of_norm)
  map_mul' f g := by
    change (∑' n : ℕ, (f.val * g.val).coeff n * x ^ n) = _
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm f.property g.property]
    congr 1
    funext n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hij, pow_add]
    ring
  commutes' a := by
    change (∑' n : ℕ, (PowerSeries.C a).coeff n * x ^ n) = a
    refine (tsum_congr fun n => ?_).trans (hasSum_ite_eq (0 : ℕ) a).tsum_eq
    by_cases hn : n = 0 <;> simp [PowerSeries.coeff_C, hn]

private lemma X_mem_converges (x : ℂ) : PowerSeries.X ∈ convergesAt x := by
  change Summable fun n : ℕ => ‖(PowerSeries.X : PowerSeries ℂ).coeff n * x ^ n‖
  refine ((hasSum_ite_eq (1 : ℕ) ‖x‖).summable).congr fun n => ?_
  by_cases hn : n = 1 <;> simp [PowerSeries.coeff_X, hn]

private lemma eval_seriesX (x : ℂ) : evalConverges x ⟨PowerSeries.X, X_mem_converges x⟩ = x := by
  change (∑' n : ℕ, (PowerSeries.X : PowerSeries ℂ).coeff n * x ^ n) = x
  refine (tsum_congr fun n => ?_).trans (hasSum_ite_eq (1 : ℕ) x).tsum_eq
  by_cases hn : n = 1 <;> simp [PowerSeries.coeff_X, hn]

end OMA.Fricke336109


open Filter Set Polynomial
open scoped BigOperators Polynomial

namespace OMA.Fricke336109

private lemma scaled_pair {Z : Type*} (q r : Z → ℂ)
    (hinf : (Set.range fun z : {z // q z ≠ 0} => r z ^ 2 / q z ^ 3).Infinite)
    (p : ℂ[X][X])
    (hp : ∀ z t, p.evalEval (t ^ 4 * q z) (t ^ 6 * r z) = 0) : p = 0 := by
  classical
  apply Polynomial.ext
  intro k
  rw [coeff_zero]
  apply eq_zero_of_infinite_isRoot
  have hi : Function.Injective (fun n : ℕ => (n : ℂ) + 1) := by
    intro m n h
    exact Nat.cast_injective (R := ℂ) (add_right_cancel h)
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨n, rfl⟩
  let x : ℂ := (n : ℂ) + 1
  have hx : x ≠ 0 := by
    dsimp [x]
    exact_mod_cast Nat.succ_ne_zero n
  change evalRingHom x (p.coeff k) = 0
  rw [← coeff_map]
  suffices p.map (evalRingHom x) = 0 by simp [this]
  apply eq_zero_of_infinite_isRoot
  let A : Set ℂ := {y | (p.map (evalRingHom x)).IsRoot y}
  have hA : (Set.range fun z : {z // q z ≠ 0} => r z ^ 2 / q z ^ 3) ⊆
      (fun y : ℂ => y ^ 2 / x ^ 3) '' A := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (x / q z) (by decide : 0 < 4)
    have htq : t ^ 4 * q z = x := by rw [ht, div_mul_cancel₀ _ z.property]
    refine ⟨t ^ 6 * r z, ?_, ?_⟩
    · change (p.map (evalRingHom x)).eval (t ^ 6 * r z) = 0
      rw [eval_map]
      rw [eval₂_evalRingHom]
      exact (congrArg (fun x => p.evalEval x (t ^ 6 * r z)) htq).symm.trans (hp z t)
    · change (t ^ 6 * r z) ^ 2 / x ^ 3 = r z ^ 2 / q z ^ 3
      apply (div_eq_div_iff (pow_ne_zero _ hx) (pow_ne_zero _ z.property)).mpr
      rw [← htq]
      ring
  exact fun hfin => hinf (hfin.image _ |>.subset hA)

private def lowestWeight (d : Fin 3 →₀ ℕ) : ℕ := d 0 + 4 * d 1 + 6 * d 2

private noncomputable def pairMonomial (d : Fin 3 →₀ ℕ) (a : ℂ) : ℂ[X][X] :=
  monomial (d 2) (monomial (d 1) a)

set_option maxHeartbeats 1200000 in
private lemma weighted_coeff (d : Fin 3 →₀ ℕ) (u v w a c : ℂ) (m : ℕ)
    (hm : m ≤ lowestWeight d) :
    (C a * (C u * X ^ 2 + C c * X) ^ d 0 * (C v * X ^ 4) ^ d 1 *
      (C w * X ^ 6) ^ d 2 : ℂ[X]).coeff m =
      if m = lowestWeight d then a * c ^ d 0 * v ^ d 1 * w ^ d 2 else 0 := by
  have H : (C a * (C u * X ^ 2 + C c * X) ^ d 0 * (C v * X ^ 4) ^ d 1 *
      (C w * X ^ 6) ^ d 2 : ℂ[X]) =
      (C a * (C u * X + C c) ^ d 0 * (C v) ^ d 1 * (C w) ^ d 2) *
        X ^ lowestWeight d := by
    have hbase : (C u * X ^ 2 + C c * X : ℂ[X]) = (C u * X + C c) * X := by ring
    rw [hbase]
    simp only [mul_pow]
    rw [← pow_mul X 4, ← pow_mul X 6]
    simp only [lowestWeight, pow_add]
    ring
  rw [H]
  split_ifs with h
  · subst m
    rw [coeff_mul_X_pow', if_pos (le_rfl), Nat.sub_self]
    simp only [coeff_zero_eq_eval_zero, eval_mul, eval_add, eval_pow, eval_C]
    rw [Polynomial.eval_X, mul_zero, zero_add]
  · rw [coeff_mul_X_pow', if_neg]
    omega

private lemma weighted_triple {Z : Type*} (P Q R : Z → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hpair : ∀ g : ℂ[X][X], (∀ z, g.evalEval (Q z) (R z) = 0) → g = 0)
    (f : MvPolynomial (Fin 3) ℂ)
    (hf : ∀ z, MvPolynomial.eval₂ C
      ![C (P z) * X ^ 2 + C c * X, C (Q z) * X ^ 4, C (R z) * X ^ 6] f = 0) : f = 0 := by
  classical
  by_contra hne
  obtain ⟨d₀, hd₀, hmin⟩ := Finset.exists_min_image f.support lowestWeight
    (MvPolynomial.support_nonempty.mpr hne)
  let m := lowestWeight d₀
  let s := f.support.filter (fun d => lowestWeight d = m)
  let g : ℂ[X][X] := ∑ d ∈ s, pairMonomial d (f.coeff d * c ^ d 0)
  have hs : d₀ ∈ s := Finset.mem_filter.mpr ⟨hd₀, rfl⟩
  have hg : ∀ z, g.evalEval (Q z) (R z) = 0 := by
    intro z
    have H := congrArg (fun p : ℂ[X] => p.coeff m) (hf z)
    simp only [MvPolynomial.eval₂_eq', Fin.prod_univ_succ, Fin.prod_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one, finsetSum_coeff, coeff_zero] at H
    change (∑ d ∈ f.support, (C (f.coeff d) *
      ((C (P z) * X ^ 2 + C c * X) ^ d 0 * ((C (Q z) * X ^ 4) ^ d 1 *
        (C (R z) * X ^ 6) ^ d 2))).coeff m) = 0 at H
    have H' : ∑ d ∈ s, f.coeff d * c ^ d 0 * Q z ^ d 1 * R z ^ d 2 = 0 := by
      rw [Finset.sum_filter]
      refine (Finset.sum_congr rfl fun d hd => ?_).trans H
      simp only [← mul_assoc]
      rw [weighted_coeff _ _ _ _ _ _ _ (hmin d hd)]
      by_cases hw : lowestWeight d = m
      · rw [if_pos hw, if_pos hw.symm]
      · rw [if_neg hw, if_neg (Ne.symm hw)]
    simpa only [g, pairMonomial, evalEval_finsetSum, evalEval, eval_monomial, eval_mul, eval_pow,
      eval_C, eval_X, mul_assoc] using H'
  have hzero := hpair g hg
  have H := congrArg (fun p : ℂ[X][X] => (p.coeff (d₀ 2)).coeff (d₀ 1)) hzero
  dsimp [g, pairMonomial] at H
  rw [finsetSum_coeff, finsetSum_coeff, Finset.sum_eq_single d₀] at H
  · simpa [coeff_monomial, MvPolynomial.mem_support_iff.mp hd₀, hc] using H
  · intro d hd hne
    have hw : lowestWeight d = lowestWeight d₀ := (Finset.mem_filter.mp hd).2
    by_cases h2 : d 2 = d₀ 2
    · by_cases h1 : d 1 = d₀ 1
      · exfalso
        apply hne
        have h0 : d 0 = d₀ 0 := by unfold lowestWeight at hw; omega
        ext i
        fin_cases i <;> assumption
      · simp [coeff_monomial, h1, h2, Ne.symm h1]
    · simp [coeff_monomial, h2, Ne.symm h2]
  · exact fun h => False.elim (h hs)

end OMA.Fricke336109


open Complex EisensteinSeries UpperHalfPlane ModularForm
open scoped MatrixGroups CongruenceSubgroup
open CongruenceSubgroup

namespace OMA.Fricke336109

private def twice (z : ℍ) : ℍ := ⟨2 * (z : ℂ), by
  simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 2) z.im_pos⟩

private def translate (z : ℍ) (n : ℕ) : ℍ := ⟨(z : ℂ) + (n : ℂ), by simpa using z.im_pos⟩

private noncomputable def fricke (z : ℍ) : ℍ := ModularGroup.S • twice z

private lemma coe_fricke (z : ℍ) : (fricke z : ℂ) = -1 / (2 * (z : ℂ)) := by
  rw [fricke, modular_S_smul]
  change (-(2 * (z : ℂ)))⁻¹ = _
  simp [neg_div]

private lemma twice_fricke (z : ℍ) : twice (fricke z) = ModularGroup.S • z := by
  apply UpperHalfPlane.ext
  change 2 * (fricke z : ℂ) = _
  rw [coe_fricke, modular_S_smul]
  change 2 * (-1 / (2 * (z : ℂ))) = (-(z : ℂ))⁻¹
  field_simp [z.ne_zero]

private noncomputable def qParam (z : ℍ) : ℂ := exp (2 * Real.pi * Complex.I * (z : ℂ))

private lemma qParam_twice (z : ℍ) : qParam (twice z) = qParam z ^ 2 := by
  unfold qParam
  rw [← Complex.exp_nat_mul]
  change exp (2 * Real.pi * Complex.I * (2 * (z : ℂ))) = exp (↑(2 : ℕ) * (2 * Real.pi * Complex.I * (z : ℂ)))
  push_cast
  congr 1
  ring

private lemma qParam_translate (z : ℍ) (n : ℕ) : qParam (translate z n) = qParam z := by
  unfold qParam
  change exp (2 * Real.pi * Complex.I * ((z : ℂ) + (n : ℂ))) = _
  rw [mul_add, Complex.exp_add, mul_comm (2 * (Real.pi : ℂ) * Complex.I) (n : ℂ),
    Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma qParam_fricke (z : ℍ) : qParam (fricke z) = exp ((-(Real.pi : ℂ) * Complex.I) / z) := by
  unfold qParam
  rw [coe_fricke]
  congr 1
  field_simp [z.ne_zero]
  <;> ring

private lemma e2_S (z : ℍ) : E2 (ModularGroup.S • z) = (z : ℂ) ^ 2 * E2 z +
    (6 / ((Real.pi : ℂ) * Complex.I)) * (z : ℂ) := by
  have h := congrFun (E2_slash_action ModularGroup.S) z
  rw [SlashInvariantForm.slash_S_apply, Pi.sub_apply, Pi.smul_apply, D2_S,
    riemannZeta_two, smul_eq_mul] at h
  rw [modular_S_smul]
  simp only [Int.reduceNeg, zpow_neg, zpow_ofNat] at h
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h' := congrArg (fun v : ℂ => v * (z : ℂ)^2) h
  change _ * (z : ℂ) ^ 2 = _ at h'
  rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ z.ne_zero), mul_one] at h'
  rw [h']
  field_simp [hp, z.ne_zero, I_ne_zero]
  ring_nf
  simp [Complex.I_sq] <;> ring

private lemma e4_S (z : ℍ) : E₄ (ModularGroup.S • z) = (z : ℂ) ^ 4 * E₄ z := by
  letI : SlashInvariantFormClass (ModularForm 𝒮ℒ 4) Γ(1) 4 :=
    Gamma_one_coe_eq_SL ▸ inferInstance
  simpa [ModularGroup.denom_S, zpow_ofNat] using
    (SlashInvariantForm.slash_action_eqn_SL'' E₄ (mem_Gamma_one ModularGroup.S) z)

private lemma e6_S (z : ℍ) : E₆ (ModularGroup.S • z) = (z : ℂ) ^ 6 * E₆ z := by
  letI : SlashInvariantFormClass (ModularForm 𝒮ℒ 6) Γ(1) 6 :=
    Gamma_one_coe_eq_SL ▸ inferInstance
  simpa [ModularGroup.denom_S, zpow_ofNat] using
    (SlashInvariantForm.slash_action_eqn_SL'' E₆ (mem_Gamma_one ModularGroup.S) z)

private noncomputable def pVal (z : ℍ) : ℂ := (E2 z + 2 * E2 (twice z)) / 3
private noncomputable def qVal (z : ℍ) : ℂ := (E₄ z + 4 * E₄ (twice z)) / 5
private noncomputable def rVal (z : ℍ) : ℂ := (E₆ z + 8 * E₆ (twice z)) / 9

private noncomputable def correction : ℂ := 8 / ((Real.pi : ℂ) * Complex.I)

private lemma correction_ne_zero : correction ≠ 0 := by
  exact div_ne_zero (by norm_num) (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero)

private lemma pVal_fricke (z : ℍ) : pVal (fricke z) =
    2 * pVal z * (z : ℂ)^2 + correction * (z : ℂ) := by
  unfold pVal correction
  rw [twice_fricke, show fricke z = ModularGroup.S • twice z by rfl, e2_S, e2_S]
  change ((2 * (z : ℂ)) ^ 2 * E2 (twice z) + (6 / ((Real.pi : ℂ) * Complex.I)) *
    (2 * (z : ℂ)) + 2 * ((z : ℂ) ^ 2 * E2 z + (6 / ((Real.pi : ℂ) * Complex.I)) * (z : ℂ))) / 3 = _
  ring

private lemma qVal_fricke (z : ℍ) : qVal (fricke z) = 4 * qVal z * (z : ℂ)^4 := by
  unfold qVal
  rw [twice_fricke, show fricke z = ModularGroup.S • twice z by rfl, e4_S, e4_S]
  change ((2 * (z : ℂ)) ^ 4 * E₄ (twice z) + 4 * ((z : ℂ) ^ 4 * E₄ z)) / 5 = _
  ring

private lemma rVal_fricke (z : ℍ) : rVal (fricke z) = 8 * rVal z * (z : ℂ)^6 := by
  unfold rVal
  rw [twice_fricke, show fricke z = ModularGroup.S • twice z by rfl, e6_S, e6_S]
  change ((2 * (z : ℂ)) ^ 6 * E₆ (twice z) + 8 * ((z : ℂ) ^ 6 * E₆ z)) / 9 = _
  ring

end OMA.Fricke336109


namespace OMA.Fricke336109

open OMA.S_mo_336109 Complex EisensteinSeries UpperHalfPlane ModularForm
open scoped ArithmeticFunction.sigma

private lemma qParam_eq (z : ℍ) : qParam z = Function.Periodic.qParam 1 z := by
  simp [qParam, Function.Periodic.qParam]

private lemma coeff_ramanujan (k : ℕ) (a : ℂ) (n : ℕ) :
    (ramanujanSeries k a).coeff n = if n = 0 then 1 else a * (σ k n : ℂ) := by
  simp [ramanujanSeries, ArithmeticFunction.sigma_apply]

private lemma ramanujan_hasSum_2 (z : ℍ) :
    HasSum (fun n => (ramanujanSeries 1 (-24)).coeff n * qParam z ^ n) (E2 z) := by
  simpa only [qParam, coeff_ramanujan, smul_eq_mul] using hasSum_qExpansion_E2 (z := z)

private lemma ramanujan_hasSum_4 (z : ℍ) :
    HasSum (fun n => (ramanujanSeries 3 240).coeff n * qParam z ^ n) (E₄ z) := by
  have h := ModularForm.hasSum_qExpansion (f := E₄) one_pos one_mem_strictPeriods_SL z
  convert h using 1
  funext n
  rw [coeff_ramanujan, qParam_eq, E_qExpansion_coeff (by decide : 3 ≤ 4)
    (by decide : Even 4)]
  norm_num [show _root_.bernoulli 4 = -1 / 30 by decide +kernel]

private lemma ramanujan_hasSum_6 (z : ℍ) :
    HasSum (fun n => (ramanujanSeries 5 (-504)).coeff n * qParam z ^ n) (E₆ z) := by
  have h := ModularForm.hasSum_qExpansion (f := E₆) one_pos one_mem_strictPeriods_SL z
  convert h using 1
  funext n
  rw [coeff_ramanujan, qParam_eq, E_qExpansion_coeff (by decide : 3 ≤ 6)
    (by decide : Even 6)]
  norm_num [show _root_.bernoulli 6 = 1 / 42 by decide +kernel]

private lemma substituteSquare_hasSum {s : PowerSeries ℂ} {x y : ℂ}
    (h : HasSum (fun n => s.coeff n * (x ^ 2) ^ n) y) :
    HasSum (fun n => (substituteSquare s).coeff n * x ^ n) y := by
  let e : ℕ → ℕ := fun n => 2 * n
  have he : Function.Injective e := by intro a b h; dsimp [e] at h; omega
  have he' : ∀ n, n ∉ Set.range e → (substituteSquare s).coeff n * x ^ n = 0 := by
    intro n hne
    have hd : ¬ (2 ∣ n) := by
      rintro ⟨k, rfl⟩
      exact hne ⟨k, rfl⟩
    simp [substituteSquare, hd]
  apply (he.hasSum_iff he').mp
  simpa [Function.comp_def, e, substituteSquare, pow_mul] using h

private noncomputable def frickeSeries (s : PowerSeries ℂ) (k : ℂ) : PowerSeries ℂ :=
  (1 + k)⁻¹ • (s + k • substituteSquare s)

private lemma frickeSeries_hasSum {s : PowerSeries ℂ} {F : ℍ → ℂ}
    (h : ∀ z, HasSum (fun n => s.coeff n * qParam z ^ n) (F z)) (k : ℂ) (z : ℍ) :
    HasSum (fun n => (frickeSeries s k).coeff n * qParam z ^ n)
      ((F z + k * F (twice z)) / (1 + k)) := by
  have h' := h (twice z)
  rw [qParam_twice] at h'
  have hsum := ((h z).add ((substituteSquare_hasSum h').mul_left k)).mul_left ((1 + k)⁻¹)
  simpa only [frickeSeries, PowerSeries.coeff_smul, map_add, smul_eq_mul, add_mul, mul_assoc,
    div_eq_inv_mul] using hsum

private noncomputable def pSer := frickeSeries (ramanujanSeries 1 (-24)) 2
private noncomputable def qSer := frickeSeries (ramanujanSeries 3 240) 4
private noncomputable def rSer := frickeSeries (ramanujanSeries 5 (-504)) 8

private lemma pSer_hasSum (z : ℍ) :
    HasSum (fun n => pSer.coeff n * qParam z ^ n) (pVal z) := by
  convert frickeSeries_hasSum ramanujan_hasSum_2 2 z using 1 <;> norm_num [pSer, pVal]

private lemma qSer_hasSum (z : ℍ) :
    HasSum (fun n => qSer.coeff n * qParam z ^ n) (qVal z) := by
  convert frickeSeries_hasSum ramanujan_hasSum_4 4 z using 1 <;> norm_num [qSer, qVal]

private lemma rSer_hasSum (z : ℍ) :
    HasSum (fun n => rSer.coeff n * qParam z ^ n) (rVal z) := by
  convert frickeSeries_hasSum ramanujan_hasSum_6 8 z using 1 <;> norm_num [rSer, rVal]

private lemma qSer_zero : qSer.constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  norm_num [qSer, frickeSeries, PowerSeries.coeff_smul, ramanujanSeries, substituteSquare]

private lemma rSer_zero : rSer.constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  norm_num [rSer, frickeSeries, PowerSeries.coeff_smul, ramanujanSeries, substituteSquare]

private lemma qSer_one : qSer.coeff 1 = 48 := by
  norm_num [qSer, frickeSeries, PowerSeries.coeff_smul, ramanujanSeries, substituteSquare]

private lemma rSer_one : rSer.coeff 1 = -56 := by
  norm_num [rSer, frickeSeries, PowerSeries.coeff_smul, ramanujanSeries, substituteSquare]

private lemma qSer_ne_zero : qSer ≠ 0 := by
  intro h
  simpa [h] using qSer_zero

private lemma ser_ratio_ne (c : ℂ) : rSer ^ 2 - PowerSeries.C c * qSer ^ 3 ≠ 0 := by
  intro h
  have hc : c = 1 := by
    have h' := congrArg PowerSeries.constantCoeff (sub_eq_zero.mp h)
    simpa [qSer_zero, rSer_zero, eq_comm] using h'
  subst c
  have h' := congrArg (PowerSeries.coeff 1) (sub_eq_zero.mp h)
  rw [map_one, one_mul, PowerSeries.coeff_one_pow, PowerSeries.coeff_one_pow,
    qSer_zero, rSer_zero, qSer_one, rSer_one] at h'
  norm_num at h'

private lemma lift_series (s : PowerSeries ℂ) (k : ℂ) :
    algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) (frickeSeries s k) =
      algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) (s + PowerSeries.C k * substituteSquare s) /
        (1 + (HahnSeries.C k : LaurentSeries ℂ)) := by
  rw [frickeSeries, Algebra.smul_def, Algebra.smul_def,
    show algebraMap ℂ (PowerSeries ℂ) k = PowerSeries.C k by rfl, map_mul,
    PowerSeries.algebraMap_eq]
  change HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C (1 + k)⁻¹) * _ = _
  rw [HahnSeries.ofPowerSeries_C, map_inv₀, map_add, map_one, div_eq_inv_mul]

end OMA.Fricke336109


namespace OMA.Fricke336109

open Complex UpperHalfPlane Polynomial

private lemma pVal_translate (z : ℍ) (n : ℕ) : pVal (translate z n) = pVal z := by
  have h := pSer_hasSum (translate z n)
  rw [qParam_translate] at h
  exact h.unique (pSer_hasSum z)

private lemma qVal_translate (z : ℍ) (n : ℕ) : qVal (translate z n) = qVal z := by
  have h := qSer_hasSum (translate z n)
  rw [qParam_translate] at h
  exact h.unique (qSer_hasSum z)

private lemma rVal_translate (z : ℍ) (n : ℕ) : rVal (translate z n) = rVal z := by
  have h := rSer_hasSum (translate z n)
  rw [qParam_translate] at h
  exact h.unique (rSer_hasSum z)

private noncomputable def pConv (z : ℍ) : convergesAt (qParam z) :=
  ⟨pSer, (pSer_hasSum z).summable.norm⟩

private noncomputable def qConv (z : ℍ) : convergesAt (qParam z) :=
  ⟨qSer, (qSer_hasSum z).summable.norm⟩

private noncomputable def rConv (z : ℍ) : convergesAt (qParam z) :=
  ⟨rSer, (rSer_hasSum z).summable.norm⟩

private lemma eval_pConv (z : ℍ) : evalConverges (qParam z) (pConv z) = pVal z :=
  (pSer_hasSum z).tsum_eq

private lemma eval_qConv (z : ℍ) : evalConverges (qParam z) (qConv z) = qVal z :=
  (qSer_hasSum z).tsum_eq

private lemma eval_rConv (z : ℍ) : evalConverges (qParam z) (rConv z) = rVal z :=
  (rSer_hasSum z).tsum_eq

set_option maxHeartbeats 1500000 in
private lemma series_eq_zero (f : PowerSeries ℂ)
    (h : ∀ z : ℍ, HasSum (fun n => f.coeff n * qParam z ^ n) 0) : f = 0 := by
  apply PowerSeries.ext
  intro n
  have h0 : UpperHalfPlane.cuspFunction 1 (0 : ℍ → ℂ) = 0 := by
    have ht : Tendsto (0 : ℂ → ℂ) (𝓝[≠] (0 : ℂ)) (𝓝 0) := tendsto_const_nhds
    funext q
    have H : (0 : ℍ → ℂ) ∘ ofComplex ∘ Function.Periodic.invQParam 1 = 0 := by rfl
    unfold UpperHalfPlane.cuspFunction Function.Periodic.cuspFunction
    rw [Function.comp_assoc, H, ht.limUnder_eq]
    by_cases hq : q = 0 <;> simp [Function.update, hq]
  have ha : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (0 : ℍ → ℂ)) 0 := by
    rw [h0]
    exact analyticAt_const
  have h' := UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction (h := 1) (f := (0 : ℍ → ℂ))
    (by norm_num) ha (c := fun n => f.coeff n)
    (fun z => by simpa only [qParam_eq, smul_eq_mul, Pi.zero_apply] using h z)
  have hz := UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction (h := 1) (f := (0 : ℍ → ℂ))
    (by norm_num) ha (c := fun _ => 0) (fun _ => by simpa using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0))
  have H := h'.hasFPowerSeriesAt.eq_formalMultilinearSeries hz.hasFPowerSeriesAt
  simpa only [FormalMultilinearSeries.coeff_ofScalars, map_zero] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) H

private lemma infinite_ratio :
    (Set.range fun z : {z : ℍ // qVal z ≠ 0} => rVal z ^ 2 / qVal z ^ 3).Infinite := by
  classical
  intro hf
  let S := hf.toFinset
  let F : PowerSeries ℂ := qSer * ∏ c ∈ S, (rSer ^ 2 - PowerSeries.C c * qSer ^ 3)
  have hf₀ : F = 0 := by
    apply series_eq_zero
    intro z
    let g : convergesAt (qParam z) := qConv z * ∏ c ∈ S,
      (rConv z ^ 2 - algebraMap ℂ (convergesAt (qParam z)) c * qConv z ^ 3)
    have hg : (g : PowerSeries ℂ) = F := by
      change (Subalgebra.val _) g = F
      simp [g, F, qConv, rConv, PowerSeries.algebraMap_apply, map_prod]
    have he : evalConverges (qParam z) g = 0 := by
      simp only [g, map_mul, map_prod, map_sub, map_pow, AlgHom.commutes,
        Algebra.algebraMap_self, RingHom.id_apply, eval_qConv, eval_rConv]
      by_cases hq : qVal z = 0
      · rw [hq, zero_mul]
      · have hmem : rVal z ^ 2 / qVal z ^ 3 ∈ S := by
          exact hf.mem_toFinset.mpr ⟨⟨z, hq⟩, rfl⟩
        rw [Finset.prod_eq_zero hmem, mul_zero]
        rw [sub_eq_zero, div_mul_cancel₀ _ (pow_ne_zero _ hq)]
    have H := g.property.of_norm.hasSum
    change HasSum (fun n => (g : PowerSeries ℂ).coeff n * qParam z ^ n)
      (evalConverges (qParam z) g) at H
    rwa [hg, he] at H
  exact (mul_ne_zero qSer_ne_zero (Finset.prod_ne_zero_iff.mpr fun c _ => ser_ratio_ne c)) hf₀

private lemma scaled_ratio :
    (Set.range fun z : {z : ℍ // 16 * qVal z ≠ 0} =>
      (64 * rVal z) ^ 2 / (16 * qVal z) ^ 3).Infinite := by
  apply infinite_ratio.mono
  rintro _ ⟨⟨z, hz⟩, rfl⟩
  refine ⟨⟨z, mul_ne_zero (by norm_num) hz⟩, ?_⟩
  change (64 * rVal z) ^ 2 / (16 * qVal z) ^ 3 = rVal z ^ 2 / qVal z ^ 3
  field_simp
  <;> ring

private lemma scaled_pair_val (g : ℂ[X][X])
    (hg : ∀ z : ℍ, g.evalEval (4 * qVal z) (8 * rVal z) = 0) : g = 0 := by
  apply scaled_pair (fun z : ℍ => 16 * qVal z) (fun z : ℍ => 64 * rVal z) scaled_ratio g
  intro z t
  let h : ℂ[X] := Polynomial.aevalAeval (C (16 * qVal z) * X ^ 4)
    (C (64 * rVal z) * X ^ 6) g
  have heval (t : ℂ) : h.eval t = g.evalEval
      (4 * (4 * qVal z * t ^ 4)) (8 * (8 * rVal z * t ^ 6)) := by
    have H : (Polynomial.aeval t).comp
        (Polynomial.aevalAeval (C (16 * qVal z) * X ^ 4) (C (64 * rVal z) * X ^ 6)) =
        Polynomial.aevalAeval (4 * (4 * qVal z * t ^ 4)) (8 * (8 * rVal z * t ^ 6)) := by
      apply Polynomial.algHom_ext'
      · ext <;> simp [Polynomial.aevalAeval_C, Polynomial.aevalAeval_X]
        <;> ring
      · simp [Polynomial.aevalAeval_Y]
        <;> ring
    simpa only [h, AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval,
      Polynomial.coe_aevalAeval_eq_evalEval] using
      congrArg (fun f : ℂ[X][X] →ₐ[ℂ] ℂ => f g) H
  have hh : h = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hi : Function.Injective (fun n : ℕ => (z : ℂ) + (n : ℂ)) := by
      intro m n h
      exact Nat.cast_injective (R := ℂ) (add_left_cancel h)
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨n, rfl⟩
    change h.eval ((z : ℂ) + n) = 0
    rw [heval]
    have hn := hg (fricke (translate z n))
    rw [qVal_fricke, rVal_fricke, qVal_translate, rVal_translate] at hn
    exact hn
  have h' := congrArg (Polynomial.eval t) hh
  rw [heval, eval_zero] at h'
  simpa only [show t ^ 4 * (16 * qVal z) = 4 * (4 * qVal z * t ^ 4) by ring,
    show t ^ 6 * (64 * rVal z) = 8 * (8 * rVal z * t ^ 6) by ring] using h'

end OMA.Fricke336109


namespace OMA.Fricke336109

open Polynomial UpperHalfPlane OMA.S_mo_336109
open scoped RatFunc

private noncomputable def transform (z : ℍ) : MvPolynomial (Fin 3) ℂ →+* ℂ[X] :=
  MvPolynomial.eval₂Hom C ![C (2 * pVal z) * X ^ 2 + C correction * X,
    C (4 * qVal z) * X ^ 4, C (8 * rVal z) * X ^ 6]

private lemma transform_eval (z : ℍ) (n : ℕ) :
    (evalRingHom ((z : ℂ) + n)).comp (transform z) =
      MvPolynomial.eval ![pVal (fricke (translate z n)), qVal (fricke (translate z n)),
        rVal (fricke (translate z n))] := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [transform]
  · intro i
    fin_cases i <;> simp [transform, pVal_fricke, qVal_fricke, rVal_fricke,
      pVal_translate, qVal_translate, rVal_translate, show (translate z n : ℂ) = (z : ℂ) + n by rfl]

private lemma analytic_relation (f : Polynomial (MvPolynomial (Fin 3) ℂ))
    (hf : ∀ z : ℍ, f.eval₂ (MvPolynomial.eval ![pVal z, qVal z, rVal z]) (qParam z) = 0) :
    f = 0 := by
  have h (z : ℍ) : f.map (transform z) = 0 := by
    apply Polynomial.Bivariate.swap.map_eq_zero_iff.mp
    refine polynomial_exp_inv_separation _ (-(Real.pi : ℂ) * Complex.I) z ?_ ?_ ?_
    · exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    · intro n
      exact (translate z n).ne_zero
    · intro n
      change (Polynomial.Bivariate.swap (f.map (transform z))).evalEval
        (Complex.exp (-(Real.pi : ℂ) * Complex.I / ((z : ℂ) + n))) ((z : ℂ) + n) = 0
      rw [← Polynomial.coe_aevalAeval_eq_evalEval, Polynomial.Bivariate.aevalAeval_swap,
        Polynomial.coe_aevalAeval_eq_evalEval, ← Polynomial.eval₂_evalRingHom,
        Polynomial.eval₂_map, transform_eval]
      simpa only [qParam_fricke, show (translate z n : ℂ) = (z : ℂ) + n by rfl] using hf (fricke (translate z n))
  apply Polynomial.ext
  intro n
  rw [coeff_zero]
  apply weighted_triple (fun z => 2 * pVal z) (fun z => 4 * qVal z)
    (fun z => 8 * rVal z) correction correction_ne_zero scaled_pair_val
  intro z
  have hz := congrArg (fun p : ℂ[X][X] => p.coeff n) (h z)
  simpa only [coeff_map, coeff_zero, transform, MvPolynomial.coe_eval₂Hom] using hz

private noncomputable def analyticFamily (z : ℍ) : Option (Fin 3) → ℂ :=
  fun i => i.elim (qParam z) (![pVal z, qVal z, rVal z] : Fin 3 → ℂ)

private lemma analytic_four (g : MvPolynomial (Option (Fin 3)) ℂ)
    (hg : ∀ z, MvPolynomial.aeval (analyticFamily z) g = 0) : g = 0 := by
  apply (MvPolynomial.optionEquivLeft ℂ (Fin 3)).map_eq_zero_iff.mp
  apply analytic_relation
  intro z
  let E := MvPolynomial.optionEquivLeft ℂ (Fin 3)
  have H : (eval₂RingHom (MvPolynomial.eval ![pVal z, qVal z, rVal z]) (qParam z)).comp
      E.toRingHom = (MvPolynomial.aeval (analyticFamily z)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [E, MvPolynomial.optionEquivLeft_C]
    · rintro (_ | i) <;> simp [E, analyticFamily]
  exact (congrArg (fun e : MvPolynomial (Option (Fin 3)) ℂ →+* ℂ => e g) H).trans (hg z)

private noncomputable def formalFamily : Option (Fin 3) → PowerSeries ℂ :=
  fun i => i.elim PowerSeries.X (![pSer, qSer, rSer] : Fin 3 → PowerSeries ℂ)

private noncomputable def convFamily (z : ℍ) : Option (Fin 3) → convergesAt (qParam z) :=
  fun i => i.elim ⟨PowerSeries.X, X_mem_converges _⟩
    (![pConv z, qConv z, rConv z] : Fin 3 → convergesAt (qParam z))

private lemma formal_four : AlgebraicIndependent ℂ formalFamily := by
  apply algebraicIndependent_iff.mpr
  intro g hg
  apply analytic_four g
  intro z
  let y := MvPolynomial.aeval (convFamily z) g
  have hval : (Subalgebra.val _).comp (MvPolynomial.aeval (convFamily z)) =
      MvPolynomial.aeval formalFamily := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    cases i with
    | none => rfl
    | some i => fin_cases i <;> rfl
  have heval : (evalConverges (qParam z)).comp (MvPolynomial.aeval (convFamily z)) =
      MvPolynomial.aeval (analyticFamily z) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    cases i with
    | none => exact eval_seriesX _
    | some i => fin_cases i <;> first | exact eval_pConv z | exact eval_qConv z | exact eval_rConv z
  have hy : y = 0 := Subtype.ext
    ((congrArg (fun f : MvPolynomial (Option (Fin 3)) ℂ →ₐ[ℂ] PowerSeries ℂ => f g) hval).trans hg)
  rw [← heval, AlgHom.comp_apply, show MvPolynomial.aeval (convFamily z) g = y by rfl, hy, map_zero]

private noncomputable def psTriple : Fin 3 → PowerSeries ℂ := ![pSer, qSer, rSer]

private lemma formal_triple : AlgebraicIndependent ℂ[X] psTriple := by
  apply algebraicIndependent_iff.mpr
  intro g hg
  let E := MvPolynomial.optionEquivRight ℂ (Fin 3)
  suffices E.symm g = 0 by simpa using congrArg E this
  apply algebraicIndependent_iff.mp formal_four
  have he : (MvPolynomial.aeval psTriple).toRingHom.comp E.toRingHom =
      (MvPolynomial.aeval formalFamily).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [E, PowerSeries.algebraMap_apply']
    · rintro (_ | i)
      · simp [E, formalFamily, PowerSeries.algebraMap_apply']
      · simp [E, formalFamily, psTriple, MvPolynomial.optionEquivRight_X_some]
  have H : MvPolynomial.aeval psTriple (E (E.symm g)) =
      MvPolynomial.aeval formalFamily (E.symm g) :=
    congrArg (fun e : MvPolynomial (Option (Fin 3)) ℂ →+* PowerSeries ℂ => e (E.symm g)) he
  simpa only [AlgEquiv.apply_symm_apply, hg] using H.symm

private lemma lift_triple (i : Fin 3) :
    algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) (psTriple i) =
      (![P₂, Q₂, R₂] : Fin 3 → LaurentSeries ℂ) i := by
  fin_cases i
  · change algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) (frickeSeries _ 2) = P₂
    rw [lift_series]
    norm_num only [P₂, map_ofNat, Nat.reduceAdd] <;> rfl
  · change algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) (frickeSeries _ 4) = Q₂
    rw [lift_series]
    norm_num only [Q₂, map_ofNat, Nat.reduceAdd] <;> rfl
  · change algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) (frickeSeries _ 8) = R₂
    rw [lift_series]
    norm_num only [R₂, map_ofNat, Nat.reduceAdd] <;> rfl

private lemma rat_isAlgebraic : Algebra.IsAlgebraic ℂ[X] (RatFunc ℂ) := by
  constructor
  intro x
  refine ⟨C x.denom * X - C x.num, ?_, ?_⟩
  · intro h
    have hc := congrArg (fun p : Polynomial ℂ[X] => p.coeff 1) h
    simpa [RatFunc.denom_ne_zero] using hc
  · simp only [map_sub, map_mul, aeval_C, aeval_X]
    rw [sub_eq_zero, mul_comm]
    exact (eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x))).mp
      (RatFunc.num_div_denom x).symm

private lemma conclusion : AlgebraicIndependent (RatFunc ℂ)
    (![P₂, Q₂, R₂] : Fin 3 → LaurentSeries ℂ) := by
  letI := rat_isAlgebraic
  apply AlgebraicIndependent.extendScalars (R := ℂ[X])
  let L : PowerSeries ℂ →ₐ[ℂ[X]] LaurentSeries ℂ :=
    { toRingHom := algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)
      commutes' := fun p => by rw [Polynomial.algebraMap_hahnSeries_apply]; rfl }
  have h := formal_triple.map' (f := L) (IsFractionRing.injective (PowerSeries ℂ) (LaurentSeries ℂ))
  convert h using 1
  funext i
  exact (lift_triple i).symm

end OMA.Fricke336109

theorem OMA.solution : type_of% @OMA.S_mo_336109.main := by
  exact OMA.Fricke336109.conclusion
