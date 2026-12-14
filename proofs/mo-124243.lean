import OMAStatements.S_mo_124243

/-!
Crux. For every pair of distinct primes p and ℓ, every natural number k, every
weight 12k modular form f on Gamma0(p), and every integral q-expansion F of f,
put d = p - 1, U = Δ(q), V = Δ(q^p), T = V/U, and G = F/U^k.
The degree-d characteristic equation of G over the coordinate T has integer
Laurent polynomial coefficients. For every i from 1 to d, the coefficient of
G^(d-i) is supported at T^e with -ki/d ≤ e ≤ pki/d. If k > 0, d divides k, and f is the
restriction of a level-one form with ℓ-unit constant coefficient, the coefficients
at T^(-k) and T^(pk) in the constant term are ℓ-units.
The two extreme monomials become (U^p/V)^k and (V^p/U)^k.
After clearing weight denominators and reducing mod ℓ, the precise statement is:

private theorem cusp_relation (p ℓ : ℕ) (hp : p.Prime) [Fact ℓ.Prime] (hne : p ≠ ℓ)
    (k : ℕ) (f : ModularForm (Level p) (12 * (k : ℤ))) (F : PowerSeries ℤ)
    (hF : PowerSeries.map (Int.castRingHom ℂ) F = qExpansion 1 f) :
    ∃ c : CuspEquation (Base p ℓ hp.ne_zero) (Laurent ℓ) (p - 1) k
      (firstRatio p ℓ hp.ne_zero) (secondRatio p ℓ hp.ne_zero)
      (seriesInLaurent (reduceSeries ℓ F)),
      (0 < k → (p - 1) ∣ k → PowerSeries.coeff 0 (reduceSeries ℓ F) ≠ 0 →
        (∃ f₀ : ModularForm 𝒮ℒ (12 * (k : ℤ)), (f₀ : ℍ → ℂ) = f) →
        IsUnit c.leftLead ∧ IsUnit c.rightLead).
-/

noncomputable section

open OMA.S_mo_124243
open UpperHalfPlane
open Filter
open scoped BigOperators MatrixGroups Polynomial Topology

private abbrev Level (p : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  ↑(CongruenceSubgroup.Gamma0 p)

private abbrev Series (ℓ : ℕ) := PowerSeries (ZMod ℓ)
private abbrev Laurent (ℓ : ℕ) := LaurentSeries (ZMod ℓ)

private def reduceSeries (ℓ : ℕ) (F : PowerSeries ℤ) : Series ℓ :=
  PowerSeries.map (Int.castRingHom (ZMod ℓ)) F

private def firstDelta (ℓ : ℕ) : Series ℓ := reduceSeries ℓ deltaSeries

private def secondDelta (p ℓ : ℕ) (hp : p ≠ 0) : Series ℓ :=
  PowerSeries.expand p hp (firstDelta ℓ)

private abbrev Base (p ℓ : ℕ) (hp : p ≠ 0) := discriminantAlgebra p ℓ hp

private def seriesInLaurent {ℓ : ℕ} (F : Series ℓ) : Laurent ℓ :=
  algebraMap (Series ℓ) (Laurent ℓ) F

private def firstRatio (p ℓ : ℕ) (hp : p ≠ 0) [Fact ℓ.Prime] : Laurent ℓ :=
  seriesInLaurent (firstDelta ℓ) ^ p / seriesInLaurent (secondDelta p ℓ hp)

private def secondRatio (p ℓ : ℕ) (hp : p ≠ 0) [Fact ℓ.Prime] : Laurent ℓ :=
  seriesInLaurent (secondDelta p ℓ hp) ^ p / seriesInLaurent (firstDelta ℓ)

private structure CuspEquation (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (d k : ℕ) (x y z : S) where
  leftLead : R
  rightLead : R
  center : ℕ → R
  left : ℕ → ℕ → R
  right : ℕ → ℕ → R
  support : ∀ i j : ℕ, i < d → j < k → (d - i) * k < d * j →
    left i j = 0 ∧ right i j = 0
  equation :
    z ^ d + (∑ i ∈ Finset.range d,
      (algebraMap R S (center i) +
        (∑ j ∈ Finset.range k, algebraMap R S (left i j) * x ^ j) +
        (∑ j ∈ Finset.range k, algebraMap R S (right i j) * y ^ j)) * z ^ i) +
      algebraMap R S leftLead * x ^ k + algebraMap R S rightLead * y ^ k = 0

private lemma iteratedDeriv_polynomial_eval (P : ℂ[X]) (n : ℕ) :
    iteratedDeriv n (fun q => P.eval q) =
      fun q => (Polynomial.derivative^[n] P).eval q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact funext fun q => Polynomial.deriv _

private lemma iteratedDeriv_polynomial_zero (P : ℂ[X]) (n : ℕ) :
    iteratedDeriv n (fun q => P.eval q) 0 = (n.factorial : ℂ) * P.coeff n := by
  rw [iteratedDeriv_polynomial_eval]
  change (Polynomial.derivative^[n] P).eval 0 = _
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp [nsmul_eq_mul, Nat.descFactorial_self]

private def deltaPartial (N : ℕ) : ℤ[X] :=
  Polynomial.X * ∏ i ∈ Finset.range N, (1 - Polynomial.X ^ (i + 1)) ^ 24

private lemma deltaPartial_coeff_stable (n N : ℕ) (hn : n ≤ N) :
    (deltaPartial N).coeff n = (deltaPartial n).coeff n := by
  induction N, hn using Nat.le_induction with
  | base => rfl
  | succ N hn ih =>
    have hprod : deltaPartial (N + 1) = deltaPartial N * (1 - Polynomial.X ^ (N + 1)) ^ 24 := by
      simp only [deltaPartial, Finset.prod_range_succ, mul_assoc]
    have hf : (Polynomial.X : ℤ[X]) ^ (n + 1) ∣ (1 - Polynomial.X ^ (N + 1)) ^ 24 - 1 := by
      have hh := sub_one_dvd_pow_sub_one (1 - (Polynomial.X : ℤ[X]) ^ (N + 1)) 24
      have hz : (Polynomial.X : ℤ[X]) ^ (N + 1) ∣ (1 - Polynomial.X ^ (N + 1)) - 1 := by
        rw [show (1 : ℤ[X]) - Polynomial.X ^ (N + 1) - 1 = -(Polynomial.X ^ (N + 1)) by ring]
        exact dvd_neg.mpr dvd_rfl
      exact (pow_dvd_pow Polynomial.X (Nat.succ_le_succ hn)).trans (hz.trans hh)
    have hdiff : (Polynomial.X : ℤ[X]) ^ (n + 1) ∣ deltaPartial (N + 1) - deltaPartial N := by
      rw [hprod, ← mul_sub_one]
      exact dvd_mul_of_dvd_right hf _
    have hcoeff := Polynomial.X_pow_dvd_iff.mp hdiff n (Nat.lt_succ_self n)
    rw [Polynomial.coeff_sub, sub_eq_zero] at hcoeff
    exact hcoeff.trans ih

private lemma deltaPartial_coeff (n : ℕ) :
    (deltaPartial n).coeff n = (OMA.S_mo_124243.deltaSeries).coeff n := by
  have hset : (Finset.range n).image Nat.succ = Finset.Icc 1 n := by
    ext m
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · rintro ⟨hm, hn⟩
      exact ⟨m - 1, by omega, by omega⟩
  rw [OMA.S_mo_124243.deltaSeries, PowerSeries.coeff_mk, deltaPartial, ← hset]
  rw [Finset.prod_image Nat.succ_injective.injOn]

private lemma delta_series_complex :
    PowerSeries.map (Int.castRingHom ℂ) OMA.S_mo_124243.deltaSeries =
      qExpansion 1 ModularForm.discriminant := by
  let s := Metric.ball (0 : ℂ) 1
  let P (N : ℕ) := (deltaPartial N).map (Int.castRingHom ℂ)
  let L (q : ℂ) := ∏' i : ℕ, (1 - q ^ (i + 1))
  have hL : TendstoLocallyUniformlyOn
      (fun N q ↦ ∏ i ∈ Finset.range N, (1 - q ^ (i + 1))) L atTop s :=
    ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn.tendstoLocallyUniformlyOn_finsetRange
  have hcL : ContinuousOn L s := ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn
  have hconst (g : ℂ → ℂ) : TendstoLocallyUniformlyOn (fun _ : ℕ ↦ g) g atTop s := by
    intro u hu q hq
    exact ⟨Set.univ, Filter.univ_mem, Filter.Eventually.of_forall fun _ y _ =>
      refl_mem_uniformity hu⟩
  have hpw (m : ℕ) : TendstoLocallyUniformlyOn
      (fun N q ↦ (∏ i ∈ Finset.range N, (1 - q ^ (i + 1))) ^ m)
      (fun q ↦ L q ^ m) atTop s := by
    induction m with
    | zero => simpa only [pow_zero] using hconst (fun _ ↦ 1)
    | succ m ih =>
      simpa only [pow_succ] using ih.fun_mul₀ hL (hcL.pow m) hcL
  have hid : TendstoLocallyUniformlyOn (fun _ : ℕ ↦ fun q : ℂ ↦ q) id atTop s :=
    hconst id
  have hP : TendstoLocallyUniformlyOn (fun N q ↦ (P N).eval q)
      (cuspFunction 1 ModularForm.discriminant) atTop s := by
    refine ((hid.fun_mul₀ (hpw 24) continuous_id.continuousOn (hcL.pow 24)).congr ?_).congr_right ?_
    · intro N q _
      simp [P, deltaPartial, Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_pow]
    · intro q hq
      rw [ModularForm.discriminant_cuspFunction_eqOn hq]
      change q * L q ^ 24 = q * ∏' i : ℕ, (1 - q ^ (i + 1)) ^ 24
      rw [(ModularForm.multipliable_one_sub_pow (by simpa [s] using hq)).tprod_pow]
  have hderiv (n : ℕ) : TendstoLocallyUniformlyOn
      (fun N q ↦ iteratedDeriv n (fun x ↦ (P N).eval x) q)
      (iteratedDeriv n (cuspFunction 1 ModularForm.discriminant)) atTop s := by
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using hP
    | succ n ih =>
      rw [iteratedDeriv_succ]
      simp_rw [iteratedDeriv_succ]
      apply ih.deriv ?_ Metric.isOpen_ball
      exact Filter.Eventually.of_forall fun N ↦ by
        rw [iteratedDeriv_polynomial_eval]
        exact Polynomial.differentiable _ |>.differentiableOn
  ext n
  have ht := (hderiv n).tendsto_at (a := (0 : ℂ)) (Metric.mem_ball_self one_pos)
  have ht' : Tendsto (fun N ↦ iteratedDeriv n (fun q ↦ (P N).eval q) 0)
      atTop (𝓝 ((n.factorial : ℂ) * ((OMA.S_mo_124243.deltaSeries).coeff n : ℂ))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with N hN
    dsimp only [P]
    rw [iteratedDeriv_polynomial_zero, Polynomial.coeff_map, deltaPartial_coeff_stable n N hN,
      deltaPartial_coeff]
    rfl
  have heq := tendsto_nhds_unique ht' ht
  rw [PowerSeries.coeff_map, qExpansion_coeff, ← heq]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp [hn, ← mul_assoc]

section

open scoped ModularForm Manifold
open ModularGroup Matrix.SpecialLinearGroup

private lemma prime_level_cosets (p : ℕ) [Fact p.Prime] (γ : SL(2, ℤ)) :
    γ ∈ CongruenceSubgroup.Gamma0 p ∨
    ∃ δ ∈ CongruenceSubgroup.Gamma0 p, ∃ n : ℤ, γ = δ * S * T ^ n := by
  by_cases hc : (γ 1 0 : ZMod p) = 0
  · exact Or.inl (CongruenceSubgroup.Gamma0_mem.mpr hc)
  · obtain ⟨n, hn⟩ := ZMod.intCast_surjective ((γ 1 1 : ZMod p) / (γ 1 0 : ZMod p))
    have he : (γ 1 0 : ZMod p) * (n : ZMod p) = (γ 1 1 : ZMod p) := by
      rw [hn, mul_div_cancel₀ _ hc]
    let δ := γ * T ^ (-n) * S⁻¹
    refine Or.inr ⟨δ, CongruenceSubgroup.Gamma0_mem.mpr ?_, n, ?_⟩
    · have hs : (S⁻¹ : SL(2, ℤ)).1 = !![0, 1; -1, 0] := by
        rw [ModularGroup.S_inv]
        decide
      change (((γ * T ^ (-n) * S⁻¹).1 1 0 : ℤ) : ZMod p) = 0
      simp only [Matrix.SpecialLinearGroup.coe_mul, hs, ModularGroup.coe_T_zpow,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', mul_zero, mul_one,
        add_zero, zero_add, Int.cast_mul, mul_neg, mul_neg_one, Int.cast_neg, Int.cast_add]
      rw [he, neg_add_cancel, neg_zero]
    · simp only [δ, mul_assoc, inv_mul_cancel_left, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]


private theorem regular_two_cusps_constant (p : ℕ) [Fact p.Prime] (f : ℍ → ℂ)
    (hf : MDiff f) (hslash : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 p →
      f ∣[(0 : ℤ)] γ = f) (hInfty : IsBoundedAtImInfty f)
    (hS : IsBoundedAtImInfty (f ∣[(0 : ℤ)] S)) :
    ∃ a : ℂ, f = Function.const ℍ a := by
  let Γ : Subgroup (GL (Fin 2) ℝ) := ↑(CongruenceSubgroup.Gamma0 p)
  have hbd {c : OnePoint ℝ} (hc : IsCusp c Γ) : OnePoint.IsBoundedAt c f 0 := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    obtain ⟨γ, rfl⟩ := isCusp_SL2Z_iff'.mp hc
    apply (OnePoint.isBoundedAt_iff_exists_SL2Z hc).mpr
    rcases prime_level_cosets p γ with hγ | ⟨δ, hδ, n, rfl⟩
    · exact ⟨γ, rfl, by rwa [hslash γ hγ]⟩
    · refine ⟨δ * S, ?_, ?_⟩
      · have hT : mapGL ℝ (T ^ n) • (OnePoint.infty : OnePoint ℝ) = OnePoint.infty := by
          rw [OnePoint.smul_infty_eq_self_iff]
          change (((T ^ n).1 1 0 : ℤ) : ℝ) = 0
          simp [ModularGroup.coe_T_zpow]
        simp only [map_mul, mul_smul, hT]
      · rw [SlashAction.slash_mul, hslash δ hδ]
        exact hS
  let g : ModularForm Γ 0 :=
    { toFun := f
      holo' := hf
      slash_action_eq' := by
        rintro _ ⟨γ, hγ, rfl⟩
        exact hslash γ hγ
      bdd_at_cusps' := hbd }
  exact g.eq_const_of_weight_zero

end

section

open PowerSeries
open scoped BigOperators

private def triangularCoeffs {R : Type*} [Ring R] (A : ℕ → ℕ → R) (b : ℕ → R)
    (n : ℕ) : R :=
  b n - ∑ j : Fin n, A n j * triangularCoeffs A b j
termination_by n
decreasing_by exact j.isLt

private theorem triangularCoeffs_spec {R : Type*} [Ring R] (A : ℕ → ℕ → R) (b : ℕ → R)
    (hA : ∀ n, A n n = 1) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), A n j * triangularCoeffs A b j) = b n := by
  rw [Finset.sum_range_succ, hA, one_mul, triangularCoeffs.eq_1 (n := n)]
  rw [Fin.sum_univ_eq_sum_range (fun j => A n j * triangularCoeffs A b j)]
  abel

private theorem triangularCoeffs_unique {R : Type*} [Ring R] (A : ℕ → ℕ → R)
    (b c : ℕ → R) (hA : ∀ n, A n n = 1)
    (hc : ∀ n, (∑ j ∈ Finset.range (n + 1), A n j * c j) = b n) :
    c = triangularCoeffs A b := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn := (hc n).trans (triangularCoeffs_spec A b hA n).symm
    simp only [Finset.sum_range_succ, hA, one_mul] at hn
    have hsum : (∑ j ∈ Finset.range n, A n j * c j) =
        ∑ j ∈ Finset.range n, A n j * triangularCoeffs A b j :=
      Finset.sum_congr rfl fun j hj => by rw [ih j (Finset.mem_range.mp hj)]
    rw [hsum] at hn
    exact add_left_cancel hn

private theorem subst_basis {R : Type*} [CommRing R] (d : ℕ) [NeZero d]
    (u t : PowerSeries R) (hu : u.constantCoeff = 1) (ht : t = X ^ d * u)
    (f : PowerSeries R) :
    ∃! g : Fin d → PowerSeries R, (∑ r : Fin d, X ^ r.val * (g r).subst t) = f := by
  let e := (Nat.divModEquiv d).trans (Equiv.prodComm ℕ (Fin d))
  have he (r : Fin d) (m : ℕ) : e.symm (r, m) = r.val + d * m := by
    simp [e, Nat.divModEquiv_symm_apply, Nat.add_comm, Nat.mul_comm]
  have ht₀ : HasSubst t := HasSubst.of_constantCoeff_zero' (by simp [ht, NeZero.ne d])
  let A (n j : ℕ) := coeff n (X ^ (e j).1.val * t ^ (e j).2)
  have hcoeff (n : ℕ) (r : Fin d) (m : ℕ) :
      coeff n (X ^ r.val * t ^ m) =
        if r.val + d * m ≤ n then coeff (n - (r.val + d * m)) (u ^ m) else 0 := by
    rw [ht, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, coeff_X_pow_mul']
  have hA (n : ℕ) : A n n = 1 := by
    have hh : (e n).1.val + d * (e n).2 = n := by
      simpa only [he, Prod.eta] using e.symm_apply_apply n
    simp only [A, hcoeff, hh, le_refl, if_true, Nat.sub_self]
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, hu, one_pow]
  have hAz (n j : ℕ) (hj : n < j) : A n j = 0 := by
    have hh : (e j).1.val + d * (e j).2 = j := by
      simpa only [he, Prod.eta] using e.symm_apply_apply j
    simp [A, hcoeff, hh, hj.not_ge]
  let read (g : Fin d → PowerSeries R) (j : ℕ) := coeff (e j).2 (g (e j).1)
  have read_inj : Function.Injective read := by
    intro g₁ g₂ h
    funext r
    ext m
    simpa only [read, Equiv.apply_symm_apply] using congrFun h (e.symm (r,m))
  have expand (g : Fin d → PowerSeries R) (n : ℕ) :
      coeff n (∑ r : Fin d, X ^ r.val * (g r).subst t) =
        ∑ j ∈ Finset.range (n + 1), A n j * read g j := by
    let B (rm : Fin d × ℕ) := A n (e.symm rm) * read g (e.symm rm)
    have hB (r : Fin d) (m : ℕ) : B (r,m) = coeff n (X ^ r.val * t ^ m) * coeff m (g r) := by
      simp [B, A, read]
    have hsmall (r : Fin d) (m : ℕ) (hm : n < m) : B (r,m) = 0 := by
      have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
      have he' := Nat.mul_le_mul_right m hd
      change A n (e.symm (r,m)) * _ = 0
      rw [hAz _ _ (by rw [he]; omega), zero_mul]
    have hrow (r : Fin d) : coeff n (X ^ r.val * (g r).subst t) =
        ∑ m ∈ Finset.range (n + 1), B (r,m) := by
      simp_rw [hB, coeff_X_pow_mul']
      split_ifs with hr
      · rw [coeff_subst' ht₀, finsum_eq_finsetSum_of_support_subset]
        · simp only [smul_eq_mul]
          exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
        · intro m hm
          apply Finset.mem_range.mpr
          by_contra! h
          apply hm
          simp only [Function.mem_support] at *
          have hz := hsmall r m (by omega)
          rw [hB, coeff_X_pow_mul', if_pos hr] at hz
          simpa [smul_eq_mul, mul_comm] using hz
      · exact (Finset.sum_eq_zero fun _ _ => zero_mul _).symm
    rw [map_sum]
    simp_rw [hrow]
    rw [← Finset.sum_product]
    have hs₁ : Function.support B ⊆ (↑((Finset.univ : Finset (Fin d)) ×ˢ Finset.range (n + 1)) : Set (Fin d × ℕ)) := by
      rintro ⟨r,m⟩ hm
      simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod, Set.mem_univ, true_and,
        Finset.mem_coe, Finset.mem_range]
      by_contra! h
      exact hm (hsmall r m (by omega))
    have hs₂ : Function.support (B ∘ e) ⊆ (↑(Finset.range (n + 1)) : Set ℕ) := by
      intro j hj
      simp only [Finset.mem_coe, Finset.mem_range]
      by_contra! h
      exact hj (by simp [B, hAz n j (show n < j by omega)])
    rw [← finsum_eq_finsetSum_of_support_subset _ hs₁, ← finsum_comp_equiv e]
    change (∑ᶠ j, (B ∘ e) j) = _
    rw [finsum_eq_finsetSum_of_support_subset _ hs₂]
    apply Finset.sum_congr rfl
    intro j _
    rw [Function.comp_apply]
    dsimp only [B]
    rw [e.symm_apply_apply j]
  let a := triangularCoeffs A (coeff · f)
  let g (r : Fin d) := PowerSeries.mk fun m => a (e.symm (r,m))
  have hg : read g = a := by
    funext j
    simp [read, g]
  refine ⟨g, ?_, ?_⟩
  · ext n
    rw [expand, hg, triangularCoeffs_spec A _ hA]
  · intro g' hg'
    apply read_inj
    rw [hg]
    apply triangularCoeffs_unique A (coeff · f) _ hA
    intro n
    rw [← expand, hg']

open HahnSeries

private abbrev ell {K : Type*} [Semiring K] (f : PowerSeries K) : LaurentSeries K :=
  HahnSeries.ofPowerSeries ℤ K f

private abbrev lx (K : Type*) [Semiring K] : LaurentSeries K := HahnSeries.single 1 1

private theorem ell_order_nonneg {K : Type*} [Field K] (f : PowerSeries K) :
    0 ≤ (ell f).order := by
  by_cases h : ell f = 0
  · simp [h]
  rw [HahnSeries.le_order_iff_forall h]
  intro j hj
  change (HahnSeries.ofPowerSeries ℤ K f).coeff j = 0
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨n, rfl⟩
  exact (not_lt_of_ge (Int.natCast_nonneg n)) hj

private theorem ell_constant {K : Type*} [Field K] (f : PowerSeries K) (hf : f.constantCoeff ≠ 0) :
    (ell f).order = 0 ∧ (ell f).leadingCoeff = f.constantCoeff := by
  have h : (ell f).coeff 0 = f.constantCoeff := by
    simpa only [Nat.cast_zero, coeff_zero_eq_constantCoeff] using LaurentSeries.coeff_coe_powerSeries f 0
  have ho := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (h.symm ▸ hf)) (ell_order_nonneg f)
  exact ⟨ho, by rwa [HahnSeries.leadingCoeff_eq, ho]⟩

private theorem subst_const {K : Type*} [Field K] {t : PowerSeries K} (ht : t.constantCoeff = 0)
    (f : PowerSeries K) : PowerSeries.constantCoeff (f.subst t) = f.constantCoeff := by
  change MvPowerSeries.constantCoeff (f.subst t) = f.constantCoeff
  rw [PowerSeries.constantCoeff_subst (HasSubst.of_constantCoeff_zero' ht), finsum_eq_single _ 0]
  · simp
  · intro n hn
    have ht' : MvPowerSeries.constantCoeff t = 0 := ht
    simp [ht', zero_pow hn]

private def localSubstHom {K : Type*} [Field K] {t : PowerSeries K}
    (ht : t.constantCoeff = 0) (ht' : ell t ≠ 0) : LaurentSeries K →+* LaurentSeries K :=
  IsLocalization.Away.lift (PowerSeries.X : PowerSeries K)
    (g := (HahnSeries.ofPowerSeries ℤ K).comp (PowerSeries.substAlgHom
      (HasSubst.of_constantCoeff_zero' ht)).toRingHom) (by
    apply isUnit_iff_ne_zero.mpr
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      PowerSeries.substAlgHom_X] using ht')

private theorem localSubstHom_ell {K : Type*} [Field K] {t : PowerSeries K}
    (ht : t.constantCoeff = 0) (ht' : ell t ≠ 0) (f : PowerSeries K) :
    localSubstHom ht ht' (ell f) = ell (f.subst t) := by
  change localSubstHom ht ht' (algebraMap (PowerSeries K) (LaurentSeries K) f) = _
  rw [localSubstHom, IsLocalization.Away.lift_eq, RingHom.comp_apply]
  change ell ((PowerSeries.substAlgHom (HasSubst.of_constantCoeff_zero' ht)) f) = ell (f.subst t)
  rw [← PowerSeries.coe_substAlgHom (HasSubst.of_constantCoeff_zero' ht)]

private theorem localSubstHom_lx {K : Type*} [Field K] {t : PowerSeries K}
    (ht : t.constantCoeff = 0) (ht' : ell t ≠ 0) : localSubstHom ht ht' (lx K) = ell t := by
  change localSubstHom ht ht' (HahnSeries.single 1 1) = ell t
  rw [← HahnSeries.ofPowerSeries_X, localSubstHom_ell, PowerSeries.subst_X (HasSubst.of_constantCoeff_zero' ht)]

private theorem lx_order {K : Type*} [Field K] : (lx K).order = 1 :=
  HahnSeries.order_single one_ne_zero

private theorem laurent_order_inv {K : Type*} [Field K] {f : LaurentSeries K} (hf : f ≠ 0) :
    (f⁻¹).order = -f.order := by
  have h := HahnSeries.order_mul hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, HahnSeries.order_one] at h
  omega

private theorem laurent_order_zpow {K : Type*} [Field K] {f : LaurentSeries K} (hf : f ≠ 0) (n : ℤ) :
    (f ^ n).order = n * f.order := by
  cases n with
  | ofNat n => simp [zpow_natCast, nsmul_eq_mul]
  | negSucc n =>
    rw [zpow_negSucc, laurent_order_inv (pow_ne_zero _ hf), HahnSeries.order_pow]
    simp [Int.negSucc_eq]
    ring

private theorem localSubstHom_order {K : Type*} [Field K] {t : PowerSeries K}
    (ht : t.constantCoeff = 0) (ht' : ell t ≠ 0) (f : LaurentSeries K) :
    (localSubstHom ht ht' f).order = (ell t).order * f.order := by
  by_cases hf : f = 0
  · simp [hf]
  have hc : f.powerSeriesPart.constantCoeff ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff,
      Nat.cast_zero, add_zero, ← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr hf
  have hc' : PowerSeries.constantCoeff (f.powerSeriesPart.subst t) ≠ 0 := by
    rwa [subst_const ht]
  have he' : ell (f.powerSeriesPart.subst t) ≠ 0 := by
    intro he
    apply hc'
    simpa [he, Nat.cast_zero, coeff_zero_eq_constantCoeff] using
      (LaurentSeries.coeff_coe_powerSeries (f.powerSeriesPart.subst t) 0).symm
  conv_lhs => rw [← LaurentSeries.single_order_mul_powerSeriesPart f]
  change (localSubstHom ht ht' (HahnSeries.single f.order 1 * ell f.powerSeriesPart)).order = _
  rw [map_mul, RatFunc.single_zpow, map_zpow₀, localSubstHom_lx,
    localSubstHom_ell, HahnSeries.order_mul (zpow_ne_zero _ ht') he', laurent_order_zpow ht',
    (ell_constant _ hc').1, add_zero, mul_comm]

private theorem laurent_residue_independent {K ι : Type*} [Field K] [Fintype ι]
    (φ : LaurentSeries K →+* LaurentSeries K) (d : ℤ)
    (hφ : ∀ f, (φ f).order = d * f.order)
    (v : ι → LaurentSeries K) (hv : ∀ i, v i ≠ 0)
    (hi : Function.Injective fun i ↦ (v i).order % d) :
    letI : Algebra (LaurentSeries K) (LaurentSeries K) := φ.toAlgebra;
    letI : Module (LaurentSeries K) (LaurentSeries K) := Algebra.toModule;
    LinearIndependent (LaurentSeries K) v := by
  classical
  letI : Algebra (LaurentSeries K) (LaurentSeries K) := φ.toAlgebra
  letI : Module (LaurentSeries K) (LaurentSeries K) := Algebra.toModule
  letI : SMul (LaurentSeries K) (LaurentSeries K) := φ.toAlgebra.toSMul
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hci
  let w (j : ι) := φ (c j) * v j
  have hw (c : LaurentSeries K) (x : LaurentSeries K) : c • x = φ c * x := rfl
  simp_rw [hw] at hc
  change (∑ j, w j) = 0 at hc
  let s := Finset.univ.filter fun j ↦ c j ≠ 0
  have his : i ∈ s := by simp [s, hci]
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image s (fun j ↦ (w j).order) ⟨i, his⟩
  have hs (k : ι) (hk : k ∈ s) : (w k).order = d * (c k).order + (v k).order := by
    have hk₀ : φ (c k) ≠ φ 0 := φ.injective.ne (Finset.mem_filter.mp hk).2
    rw [map_zero] at hk₀
    change (φ (c k) * v k).order = _
    rw [HahnSeries.order_mul hk₀ (hv k), hφ]
  have hlt (k : ι) (hk : k ∈ s) (hkj : k ≠ j) : (w j).order < (w k).order := by
    refine lt_of_le_of_ne (hjmin k hk) fun he ↦ hkj (hi ?_)
    have h := congrArg (· % d) he
    rw [hs j hj, hs k hk] at h
    simpa [add_comm (d * _), Int.add_mul_emod_self_left] using h.symm
  have hsum := congrArg (HahnSeries.coeff.addMonoidHom (w j).order) hc
  rw [map_sum, map_zero, Finset.sum_eq_single j] at hsum
  · change (w j).coeff (w j).order = 0 at hsum
    rw [← HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq_zero] at hsum
    have hcj : c j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hj₀ : φ (c j) ≠ φ 0 := φ.injective.ne hcj
    rw [map_zero] at hj₀
    exact mul_ne_zero hj₀ (hv j) hsum
  · intro k _ hkj
    change (w k).coeff (w j).order = 0
    by_cases hck : c k = 0
    · simp [w, hck]
    · exact HahnSeries.coeff_eq_zero_of_lt_order (hlt k (by simp [s, hck]) hkj)
  · simp

private theorem ell_exists_of_order_nonneg {K : Type*} [Field K] (f : LaurentSeries K)
    (hf : 0 ≤ f.order) : ∃ F : PowerSeries K, ell F = f := by
  refine ⟨PowerSeries.X ^ f.order.toNat * f.powerSeriesPart, ?_⟩
  exact LaurentSeries.X_order_mul_powerSeriesPart (Int.toNat_of_nonneg hf)

set_option maxHeartbeats 600000 in
private theorem local_power_basis {K : Type*} [Field K] (d : ℕ) [NeZero d]
    (u t : PowerSeries K) (hu : u.constantCoeff = 1) (ht : t = X ^ d * u)
    (ht₀ : t.constantCoeff = 0) (ht' : ell t ≠ 0) (ho : (ell t).order = (d : ℤ)) :
    letI : Algebra (LaurentSeries K) (LaurentSeries K) := (localSubstHom ht₀ ht').toAlgebra;
    letI : Module (LaurentSeries K) (LaurentSeries K) := Algebra.toModule;
    ∃ b : Module.Basis (Fin d) (LaurentSeries K) (LaurentSeries K), ∀ i, b i = lx K ^ i.val := by
  let φ := localSubstHom ht₀ ht'
  letI : Algebra (LaurentSeries K) (LaurentSeries K) := φ.toAlgebra
  letI : Module (LaurentSeries K) (LaurentSeries K) := Algebra.toModule
  letI : SMul (LaurentSeries K) (LaurentSeries K) := φ.toAlgebra.toSMul
  let v (i : Fin d) := lx K ^ i.val
  have hv₀ : lx K ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hv : ∀ i, (v i).order = (i.val : ℤ) := by
    intro i
    simp [v, lx_order]
  have hli := laurent_residue_independent φ (d : ℤ)
    (fun f ↦ by rw [localSubstHom_order, ho]) v (fun i ↦ pow_ne_zero _ hv₀) (by
      intro i j h
      change (v i).order % (d : ℤ) = (v j).order % (d : ℤ) at h
      rw [hv, hv, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast i.isLt),
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast j.isLt)] at h
      exact Fin.ext (Int.ofNat.inj h))
  refine ⟨Module.Basis.mk hli ?_, fun i ↦ Module.Basis.mk_apply _ _ i⟩
  intro f _
  let n := (-f.order).toNat
  have hF : 0 ≤ ((ell t)^n * f).order := by
    by_cases hf : f = 0
    · simp [hf]
    rw [HahnSeries.order_mul (pow_ne_zero _ ht') hf, HahnSeries.order_pow, ho]
    have hd : 1 ≤ (d : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    have hn := Int.mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg n)
    dsimp only [n] at hn
    rw [nsmul_eq_mul]
    push_cast
    dsimp only [n]
    omega
  obtain ⟨F, hF'⟩ := ell_exists_of_order_nonneg _ hF
  obtain ⟨g, hg, _⟩ := subst_basis d u t hu ht F
  have he : ∑ i : Fin d, φ (ell (g i)) * v i = (ell t)^n * f := by
    rw [← hF', ← hg]
    change _ = HahnSeries.ofPowerSeries ℤ K (∑ i : Fin d, X ^ i.val * (g i).subst t)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change φ (ell (g i)) * v i = HahnSeries.ofPowerSeries ℤ K (X ^ i.val * (g i).subst t)
    rw [map_mul, map_pow, HahnSeries.ofPowerSeries_X]
    dsimp only [φ, v, lx]
    rw [localSubstHom_ell]
    exact mul_comm _ _
  have he' : f = ∑ i : Fin d, ((lx K ^ n)⁻¹ * ell (g i)) • v i := by
    have hw (c : LaurentSeries K) (x : LaurentSeries K) : c • x = φ c * x := rfl
    have hφ : φ (lx K) = ell t := localSubstHom_lx ht₀ ht'
    simp_rw [hw, map_mul, map_inv₀, map_pow, hφ, mul_assoc]
    rw [← Finset.mul_sum, he, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ht'), one_mul]
  rw [he']
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, rfl⟩)

private lemma pole_generators {K : Type*} [Field K]
    (R : Subalgebra K (LaurentSeries K)) (t : LaurentSeries K) (ht : t ∈ R)
    (d : ℕ) (hd : 0 < d) (ht0 : t ≠ 0) (hto : t.order = -(d : ℤ))
    (hreg : ∀ a ∈ R, 0 ≤ a.order → ∃ c : K, a = algebraMap K (LaurentSeries K) c) :
    ∃ b : Fin d → LaurentSeries K, (∀ i, b i ∈ R) ∧
      (∀ i, b i ≠ 0 → (- (b i).order).toNat % d = i.val) ∧
      ∀ a ∈ R, ∃ f : Fin d → K[X], a = ∑ i, (Polynomial.aeval t (f i)) * b i := by
  classical
  let L := LaurentSeries K
  have hC (c : K) : algebraMap K L c = HahnSeries.single (0 : ℤ) c := by
    exact (LaurentSeries.algebraMap_apply K c).trans (HahnSeries.C_apply c)
  have hLC (c : K) : (algebraMap K L c).leadingCoeff = c := by
    rw [hC c, HahnSeries.leadingCoeff_of_single]
  let P (i : Fin d) (n : ℕ) :=
    ∃ a ∈ R, a ≠ 0 ∧ a.order = -(n : ℤ) ∧ n % d = i.val
  have horder (a : L) (ha : a ∈ R) (ha0 : a ≠ 0) : a.order ≤ 0 := by
    by_contra! h
    obtain ⟨c, rfl⟩ := hreg a ha h.le
    have hc : c ≠ 0 := fun hz => ha0 (by simp [hz])
    rw [hC c] at h
    simpa [HahnSeries.order_single hc] using h
  let b (i : Fin d) := if h : ∃ n, P i n then (Nat.find_spec h).choose else (0 : L)
  have hb (i : Fin d) (h : ∃ n, P i n) :
      b i ∈ R ∧ b i ≠ 0 ∧ (b i).order = -(Nat.find h : ℤ) ∧ Nat.find h % d = i.val := by
    simpa only [b, dif_pos h] using (Nat.find_spec h).choose_spec
  have hbR (i : Fin d) : b i ∈ R := by
    by_cases h : ∃ n, P i n
    · exact (hb i h).1
    · simp [b, h]
  refine ⟨b, hbR, ?_, ?_⟩
  · intro i h
    by_cases h' : ∃ n, P i n
    · simpa [(hb i h').2.2.1] using (hb i h').2.2.2
    · simp [b, h'] at h
  · suffices h : ∀ n : ℕ, ∀ a ∈ R, a ≠ 0 → a.order = -(n : ℤ) →
        ∃ f : Fin d → K[X], a = ∑ i, Polynomial.aeval t (f i) * b i by
      intro a ha
      by_cases ha0 : a = 0
      · exact ⟨0, by simp [ha0]⟩
      · have hle := horder a ha ha0
        exact h (-a.order).toNat a ha ha0 (by omega)
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a ha ha0 hao
      let i : Fin d := ⟨n % d, Nat.mod_lt _ hd⟩
      have hi : P i n := ⟨a, ha, ha0, hao, rfl⟩
      have hex : ∃ n, P i n := ⟨n, hi⟩
      let k := Nat.find hex
      obtain ⟨_, hb₀, hbo, hkmod⟩ := hb i hex
      have hk : k ≤ n := Nat.find_min' hex hi
      have hm : n - k = d * ((n - k) / d) := by
        have hh : n % d = k % d := hkmod.symm
        have hn₁ := Nat.mod_add_div n d
        have hn₂ := Nat.mod_add_div k d
        have hdvd : d ∣ n - k := ⟨n / d - k / d, by
          rw [Nat.mul_sub_left_distrib]
          omega⟩
        exact (Nat.mul_div_cancel' hdvd).symm
      let m := (n - k) / d
      let w := t ^ m * b i
      have hwR : w ∈ R := R.mul_mem (R.pow_mem ht _) (hbR i)
      have hw₀ : w ≠ 0 := mul_ne_zero (pow_ne_zero _ ht0) hb₀
      have htpo : (t ^ m).order = (m : ℤ) * t.order := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, HahnSeries.order_mul_of_ne_zero
              (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr (pow_ne_zero _ ht0))
                (HahnSeries.leadingCoeff_ne_zero.mpr ht0)), ih]
          push_cast
          ring
      have hwo : w.order = a.order := by
        dsimp only [w]
        rw [HahnSeries.order_mul_of_ne_zero
            (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr (pow_ne_zero _ ht0))
              (HahnSeries.leadingCoeff_ne_zero.mpr hb₀)), htpo, hto, hbo, hao]
        change (m : ℤ) * -(d : ℤ) + -(k : ℤ) = -(n : ℤ)
        have hm' : n - k = d * m := hm
        have hh : n = d * m + k := by omega
        have hhZ := congrArg (fun r : ℕ => (r : ℤ)) hh
        push_cast at hhZ
        linarith [mul_comm (m : ℤ) (d : ℤ)]
      let c : K := a.leadingCoeff / w.leadingCoeff
      have hc : c ≠ 0 := div_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr ha0)
        (HahnSeries.leadingCoeff_ne_zero.mpr hw₀)
      let v := algebraMap K L c * w
      have hvR : v ∈ R := R.mul_mem (R.algebraMap_mem c) hwR
      have hvc0 : (algebraMap K L c).leadingCoeff ≠ 0 := by
        simpa only [hLC c] using hc
      have hv₀ : v ≠ 0 :=
        mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mp hvc0) hw₀
      have hvo : v.order = a.order := by
        dsimp only [v]
        rw [HahnSeries.order_mul_of_ne_zero
            (mul_ne_zero hvc0 (HahnSeries.leadingCoeff_ne_zero.mpr hw₀)), hwo]
        rw [hC c]
        rw [HahnSeries.order_single hc, zero_add]
      have hvc : v.leadingCoeff = a.leadingCoeff := by
        dsimp only [v]
        rw [HahnSeries.leadingCoeff_mul, hLC c]
        exact div_mul_cancel₀ _ (HahnSeries.leadingCoeff_ne_zero.mpr hw₀)
      let a' := a - v
      have ha' : a' ∈ R := R.sub_mem ha hvR
      have hf : ∃ f : Fin d → K[X], a' = ∑ j, Polynomial.aeval t (f j) * b j := by
        by_cases ha'0 : a' = 0
        · exact ⟨0, by simp [ha'0]⟩
        · have hincr := HahnSeries.le_orderTop_of_leadingCoeff_eq
            ((HahnSeries.order_eq_orderTop_of_ne_zero ha0).symm)
            (((HahnSeries.order_eq_orderTop_of_ne_zero hv₀).symm).trans (congrArg (fun x : ℤ => (x : WithTop ℤ)) hvo))
            hvc.symm
          change (a.order : WithTop ℤ) < a'.orderTop at hincr
          have hincr' : a.order < a'.order := by
            rw [← HahnSeries.order_eq_orderTop_of_ne_zero ha'0, WithTop.coe_lt_coe] at hincr
            exact hincr
          have hnonpos := horder a' ha' ha'0
          exact ih (-a'.order).toNat (by omega) a' ha' ha'0 (by omega)
      obtain ⟨f, hf⟩ := hf
      refine ⟨fun j => f j + if j = i then Polynomial.monomial m c else 0, ?_⟩
      simp only [map_add, add_mul, Finset.sum_add_distrib]
      rw [← hf, Finset.sum_eq_single i]
      · simp only [if_pos, Polynomial.aeval_monomial, smul_eq_mul, ← mul_assoc]
        change a = a - v + (algebraMap K L c * t ^ m) * b i
        rw [mul_assoc]
        exact (sub_add_cancel a v).symm
      · intro j _ hj
        simp [hj]
      · simp

private theorem charpoly_coeff_smul {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (c : R) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    (c • M).charpoly.coeff (Fintype.card ι - k) =
      c ^ k * M.charpoly.coeff (Fintype.card ι - k) := by
  rw [Matrix.charpoly_coeff_eq_sum_minors _ _ hk, Matrix.charpoly_coeff_eq_sum_minors _ _ hk,
    mul_left_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  change (-1 : R) ^ k * (c • M.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det = _
  rw [Matrix.det_smul, Fintype.card_coe,
    (Finset.mem_powersetCard.mp hs).2]

private theorem charpoly_coeff_scale_diag {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (u : ι → K) (hu : ∀ i, u i ≠ 0) (c : K)
    (k : ℕ) (hk : k ≤ Fintype.card ι) :
    (Matrix.of fun i j ↦ c * u i * A i j * (u j)⁻¹).charpoly.coeff (Fintype.card ι - k) =
      c ^ k * A.charpoly.coeff (Fintype.card ι - k) := by
  let D := Matrix.diagonal u
  let E := Matrix.diagonal fun i ↦ (u i)⁻¹
  have h : Matrix.of (fun i j ↦ c * u i * A i j * (u j)⁻¹) = (D * (c • A)) * E := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [D, E, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have he : E * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    congr 1
    funext i
    exact inv_mul_cancel₀ (hu i)
  rw [h, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, he, one_mul, charpoly_coeff_smul _ _ _ hk]

private theorem order_sum_distinct {K ι : Type*} [Field K] [Fintype ι]
    (v : ι → LaurentSeries K) (i : ι) (hi : v i ≠ 0)
    (hlt : ∀ j, j ≠ i → v j ≠ 0 → (v i).order < (v j).order) :
    (∑ j, v j) ≠ 0 ∧ (∑ j, v j).order = (v i).order ∧
      (∑ j, v j).leadingCoeff = (v i).leadingCoeff := by
  classical
  have hsum (q : ℤ) : (∑ j, v j).coeff q = ∑ j, (v j).coeff q :=
    map_sum (HahnSeries.coeff.addMonoidHom q) _ _
  have hlead : (∑ j, v j).coeff (v i).order = (v i).leadingCoeff := by
    rw [hsum, Finset.sum_eq_single i, HahnSeries.leadingCoeff_eq]
    · intro j _ hji
      by_cases hj : v j = 0
      · simp [hj]
      · exact HahnSeries.coeff_eq_zero_of_lt_order (hlt j hji hj)
    · simp
  have hlead0 : (∑ j, v j).coeff (v i).order ≠ 0 := by
    rw [hlead]
    exact HahnSeries.leadingCoeff_ne_zero.mpr hi
  have hsum0 : (∑ j, v j) ≠ 0 := by
    rintro h
    simp [h] at hlead0
  have ho : (∑ j, v j).order = (v i).order := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hlead0)
      ((HahnSeries.le_order_iff_forall hsum0).mpr fun q hq ↦ ?_)
    rw [hsum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hji : j = i
    · subst j
      exact HahnSeries.coeff_eq_zero_of_lt_order hq
    by_cases hj : v j = 0
    · simp [hj]
    · exact HahnSeries.coeff_eq_zero_of_lt_order (hq.trans (hlt j hji hj))
  exact ⟨hsum0, ho, by rwa [HahnSeries.leadingCoeff_eq, ho]⟩

private theorem order_sum_le_of_distinct {K ι : Type*} [Field K] [Fintype ι]
    (v : ι → LaurentSeries K)
    (h : ∀ i j, i ≠ j → v i ≠ 0 → v j ≠ 0 → (v i).order ≠ (v j).order)
    (i : ι) (hi : v i ≠ 0) :
    (∑ j, v j).order ≤ (v i).order := by
  classical
  let s := Finset.univ.filter fun j ↦ v j ≠ 0
  have his : i ∈ s := by simp [s, hi]
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image s (fun j ↦ (v j).order) ⟨i, his⟩
  have hj₀ := (Finset.mem_filter.mp hj).2
  have hh : ∀ k, k ≠ j → v k ≠ 0 → (v j).order < (v k).order := by
    intro k hkj hk
    exact lt_of_le_of_ne (hmin k (by simp [s, hk])) (h j k hkj.symm hj₀ hk)
  rw [(order_sum_distinct v j hj₀ hh).2.1]
  exact hmin i his

set_option maxHeartbeats 600000 in
private theorem local_charpoly_order {K : Type*} [Field K] {d : ℕ}
    (φ : LaurentSeries K →+* LaurentSeries K)
    (hφ : ∀ a, (φ a).order = (d : ℤ) * a.order)
    (A : Matrix (Fin d) (Fin d) (LaurentSeries K)) (g : LaurentSeries K) (hg : g ≠ 0)
    (hA : ∀ j : Fin d, g * lx K ^ j.val = ∑ i : Fin d, φ (A i j) * lx K ^ i.val)
    (k : ℕ) (hk : k ≤ d) (hc : A.charpoly.coeff (d - k) ≠ 0) :
    (k : ℤ) * g.order ≤ (d : ℤ) * (A.charpoly.coeff (d - k)).order := by
  classical
  let m := g.order
  have hq : lx K ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hqpow (n : ℕ) : (lx K ^ n).order = (n : ℤ) := by simp
  let B := A.map φ
  let N : Matrix (Fin d) (Fin d) (LaurentSeries K) :=
    Matrix.of fun i j ↦ lx K ^ (-m) * lx K ^ i.val * B i j * (lx K ^ j.val)⁻¹
  have hNo (i j : Fin d) : 0 ≤ (N i j).order := by
    by_cases h : B i j = 0
    · simp [N, h]
    let w (i : Fin d) := φ (A i j) * lx K ^ i.val
    have hw (a : Fin d) (ha : w a ≠ 0) : (w a).order = (d : ℤ) * (A a j).order + a.val := by
      change (φ (A a j) * lx K ^ a.val).order = _
      rw [HahnSeries.order_mul (left_ne_zero_of_mul ha) (pow_ne_zero _ hq), hφ, hqpow]
    have hwo (a b : Fin d) (hab : a ≠ b) (ha : w a ≠ 0) (hb : w b ≠ 0) :
        (w a).order ≠ (w b).order := by
      intro he
      have hh := congrArg (· % (d : ℤ)) he
      have ha' : (a.val : ℤ) < (d : ℤ) := by exact_mod_cast a.isLt
      have hb' : (b.val : ℤ) < (d : ℤ) := by exact_mod_cast b.isLt
      simp only [hw a ha, hw b hb, add_comm ((d : ℤ) * _), Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) ha', Int.emod_eq_of_lt (Int.natCast_nonneg _) hb'] at hh
      exact hab (Fin.ext (Int.ofNat.inj hh))
    have hwi : w i ≠ 0 := mul_ne_zero h (pow_ne_zero _ hq)
    have hmin := order_sum_le_of_distinct w hwo i hwi
    change (∑ a : Fin d, φ (A a j) * lx K ^ a.val).order ≤ _ at hmin
    rw [← hA j, HahnSeries.order_mul hg (pow_ne_zero _ hq), hqpow, hw i hwi] at hmin
    change 0 ≤ (lx K ^ (-m) * lx K ^ i.val * B i j * (lx K ^ j.val)⁻¹).order
    rw [HahnSeries.order_mul (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hq) (pow_ne_zero _ hq)) h)
        (inv_ne_zero (pow_ne_zero _ hq)),
      HahnSeries.order_mul (mul_ne_zero (zpow_ne_zero _ hq) (pow_ne_zero _ hq)) h,
      HahnSeries.order_mul (zpow_ne_zero _ hq) (pow_ne_zero _ hq),
      laurent_order_zpow hq, lx_order, mul_one, hqpow,
      laurent_order_inv (pow_ne_zero _ hq), hqpow]
    have hb : (B i j).order = (d : ℤ) * (A i j).order := hφ _
    rw [hb]
    dsimp only [m]
    omega
  choose N' hN' using fun i j ↦ ell_exists_of_order_nonneg (N i j) (hNo i j)
  let P : Matrix (Fin d) (Fin d) (PowerSeries K) := Matrix.of N'
  have hp : P.map (HahnSeries.ofPowerSeries ℤ K) = N := by
    apply Matrix.ext
    intro i j
    exact hN' i j
  have hN (n : ℕ) : 0 ≤ (N.charpoly.coeff n).order := by
    rw [← hp, Matrix.charpoly_map, Polynomial.coeff_map]
    exact ell_order_nonneg _
  have he := charpoly_coeff_scale_diag B (fun i ↦ lx K ^ i.val)
    (fun i ↦ pow_ne_zero _ hq) (lx K ^ (-m)) k (by simpa using hk)
  simp only [Fintype.card_fin] at he
  change N.charpoly.coeff (d - k) = _ at he
  have he' : B.charpoly.coeff (d - k) = φ (A.charpoly.coeff (d - k)) := by
    rw [← Polynomial.coeff_map, Matrix.charpoly_map]
  have hB : B.charpoly.coeff (d - k) ≠ 0 := by
    rw [he']
    exact (φ.injective.ne hc).trans_eq (map_zero φ)
  have hn := hN (d - k)
  rw [he, HahnSeries.order_mul (pow_ne_zero _ (zpow_ne_zero _ hq)) hB,
    HahnSeries.order_pow, laurent_order_zpow hq, lx_order, mul_one, he', hφ] at hn
  change 0 ≤ (k : ℤ) * -m + _ at hn
  dsimp only [m] at hn
  rw [mul_neg] at hn
  omega

end

section

open Filter UpperHalfPlane ModularGroup Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup ConjAct
open scoped MatrixGroups ModularForm Manifold Pointwise Topology

private abbrev OtherLevel (p : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  toConjAct (mapGL ℝ S)⁻¹ • Level p

private lemma gamma0_period (p : ℕ) : (1 : ℝ) ∈ (Level p).strictPeriods := by
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem]
  · exact AddSubgroup.mem_zmultiples (1 : ℝ)
  · rw [CongruenceSubgroup.Gamma0_mem]
    norm_num [ModularGroup.coe_T]

private lemma other_period (p : ℕ) : (p : ℝ) ∈ (OtherLevel p).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    ← ConjAct.toConjAct_inv, inv_inv, ConjAct.toConjAct_smul]
  have hT : Matrix.SpecialLinearGroup.mapGL ℝ (T ^ (p : ℤ)) = upperRightHom (p : ℝ) := by
    ext i j
    have h (i j : Fin 2) :
        (((T ^ (p : ℤ)).1 i j : ℤ) : ℝ) = (upperRightHom (p : ℝ)).1 i j := by
      rw [ModularGroup.coe_T_zpow]
      fin_cases i <;> fin_cases j <;> simp
    exact h i j
  rw [← hT, ← map_inv, ← map_mul, ← map_mul]
  refine ⟨_, CongruenceSubgroup.Gamma0_mem.mpr ?_, rfl⟩
  have hs : (S⁻¹ : SL(2, ℤ)).1 = !![0, 1; -1, 0] := by rw [ModularGroup.S_inv]; decide
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    ModularGroup.coe_S, hs, ModularGroup.coe_T_zpow]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma qParam_mul_width (a : ℝ) (n : ℕ) (hn : n ≠ 0) (z : ℍ) :
    Function.Periodic.qParam a z = Function.Periodic.qParam (a * n) z ^ n := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  by_cases ha : a = 0
  · simp [ha]
  · have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    field_simp

private lemma qExpansion_rescale_aux {f g : ℍ → ℂ} {h h' : ℝ} (hh : 0 < h)
    (n : ℕ) (hn : n ≠ 0)
    (hg : AnalyticAt ℂ (cuspFunction h g) 0)
    (hf : ∀ z : ℍ, HasSum (fun m ↦ (qExpansion h' f).coeff m *
      (Function.Periodic.qParam h z ^ n) ^ m) (g z)) :
    qExpansion h g = PowerSeries.expand n hn (qExpansion h' f) := by
  letI : FunLike (ℍ → ℂ) ℍ ℂ := ⟨id, fun _ _ h ↦ h⟩
  ext k
  symm
  let c (m : ℕ) := PowerSeries.coeff m (PowerSeries.expand n hn (qExpansion h' f))
  have hg' : AnalyticAt ℂ (cuspFunction h (⇑g)) 0 := hg
  have hgoal (hseries : ∀ z : ℍ, HasSum (fun m ↦ c m * (Function.Periodic.qParam h z) ^ m) (g z)) :
      c k = PowerSeries.coeff k (qExpansion h g) := by
    exact UpperHalfPlane.qExpansion_coeff_unique (f := g) (c := c) hh hg'
      (fun z ↦ by
        change HasSum (fun m ↦ c m * Function.Periodic.qParam h z ^ m) (g z)
        exact hseries z) k
  apply hgoal
  intro z
  let a (m : ℕ) := (qExpansion h' f).coeff m * (Function.Periodic.qParam h z ^ n) ^ m
  have he : Function.Injective (fun m : ℕ ↦ n * m) := fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_ne_zero hn) h
  have hs : HasSum (Function.extend (fun m : ℕ ↦ n * m) a 0) (g z) :=
    (hasSum_extend_zero he).mpr (hf z)
  apply hs.congr_fun
  intro m
  by_cases hm : m ∈ Set.range (fun j : ℕ ↦ n * j)
  · obtain ⟨j, rfl⟩ := hm
    rw [he.extend_apply]
    simp [a, c, PowerSeries.coeff_expand_mul, pow_mul, smul_eq_mul]
  · dsimp only [c]
    rw [Function.extend_apply' _ _ _ hm, PowerSeries.coeff_expand_of_not_dvd]
    · simp [c]
    · rintro ⟨j, hj⟩
      exact hm ⟨j, hj.symm⟩

private lemma qExpansion_rescale {f : ℍ → ℂ} {h : ℝ}
    (hh : 0 < h) (hfper : Function.Periodic (f ∘ ofComplex) h)
    (hfhol : MDiff f) (hfbd : IsBoundedAtImInfty f)
    (n : ℕ) (hn : n ≠ 0) (hfper' : Function.Periodic (f ∘ ofComplex) (↑(h * (n : ℝ)) : ℂ)) :
    qExpansion (h * (n : ℝ)) f = PowerSeries.expand n hn (qExpansion h f) := by
  have hh' : 0 < h * (n : ℝ) := mul_pos hh (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  apply qExpansion_rescale_aux hh' n hn (analyticAt_cuspFunction_zero hh' hfper' hfhol hfbd)
  intro z
  rw [← qParam_mul_width h n hn z]
  simpa [smul_eq_mul] using hasSum_qExpansion hh hfper hfhol hfbd z

private def dil (p : ℝ) (hp : p ≠ 0) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![p, 0; 0, 1] (by simpa [Matrix.det_fin_two] using hp)

private lemma dil_apply (p : ℝ) (hp : 0 < p) (z : ℍ) :
    ((dil p hp.ne' • z : ℍ) : ℂ) = p * z := by
  have hd : (dil p hp.ne').det.val = p := by simp [dil, Matrix.det_fin_two]
  rw [coe_smul_of_det_pos (hd.symm ▸ hp)]
  simp [num, denom, dil]

private lemma translate_dil (p : ℕ) (hp : p ≠ 0) :
    Level p ≤ toConjAct (dil p (Nat.cast_ne_zero.mpr hp))⁻¹ •
      (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, inv_inv,
    ConjAct.toConjAct_smul]
  have hpd : (p : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (CongruenceSubgroup.Gamma0_mem.mp hγ)
  obtain ⟨c, hc⟩ := hpd
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![γ 0 0, (p : ℤ) * γ 0 1; c, γ 1 1]
  have hA : A.det = 1 := by
    have hg := γ.property
    rw [Matrix.det_fin_two] at hg ⊢
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hc] at hg
    linarith only [show (p : ℤ) * γ 0 1 * c = γ 0 1 * ((p : ℤ) * c) by ring, hg]
  let δ : SL(2, ℤ) := ⟨A, hA⟩
  change _ ∈ (MonoidHom.range (Matrix.SpecialLinearGroup.mapGL ℝ))
  refine ⟨δ, ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext
  ext i j
  change (((mapGL ℝ δ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
      (dil (p : ℝ) _).val) i j = ((dil (p : ℝ) _).val *
        ((mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) i j
  change ((↑(δ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * (dil (p : ℝ) _).val) i j =
    ((dil (p : ℝ) _).val * (↑(γ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) i j
  rw [Matrix.SpecialLinearGroup.coe_matrix_coe, Matrix.SpecialLinearGroup.coe_matrix_coe]
  have hcR : (γ 1 0 : ℝ) = (p : ℝ) * (c : ℝ) := by exact_mod_cast hc
  fin_cases i <;> fin_cases j <;>
    simp [δ, A, dil, Matrix.SpecialLinearGroup.map_apply_coe,
      Matrix.mul_apply, Fin.sum_univ_two, hcR, hp, mul_comm]

private def restrictLevel {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (h : Γ' ≤ Γ) (f : ModularForm Γ k) : ModularForm Γ' k where
  toFun := f
  holo' := f.holo'
  slash_action_eq' γ hγ := f.slash_action_eq' γ (h hγ)
  bdd_at_cusps' hc := f.bdd_at_cusps' (hc.mono h)

private lemma dil_det (p : ℝ) (hp : p ≠ 0) : (dil p hp).det.val = p := by
  simp [dil, Matrix.det_fin_two]

private lemma dil_slash (p : ℝ) (hp : 0 < p) (k : ℤ) (f : ℍ → ℂ) :
    f ∣[k] dil p hp.ne' = (↑p : ℂ) ^ (k - 1) • (fun z ↦ f (dil p hp.ne' • z)) := by
  ext z
  have hd : denom (dil p hp.ne') z = 1 := by simp [denom, dil]
  rw [ModularForm.slash_apply, dil_det, abs_of_pos hp, hd]
  have hd' : 0 < (dil p hp.ne').det.val := by rwa [dil_det]
  have hσ : σ (dil p hp.ne') = ContinuousAlgEquiv.refl ℝ ℂ := by
    unfold σ
    rw [if_pos hd']
  rw [hσ]
  simp [mul_comm]

private def deltaP (p : ℕ) (hp : 0 < p) : ModularForm (Level p) 12 :=
  ((p : ℂ) ^ (-(11 : ℤ))) •
    restrictLevel (translate_dil p hp.ne') (ModularForm.translate CuspForm.discriminant
      (dil p (Nat.cast_ne_zero.mpr hp.ne')))

private lemma deltaP_apply (p : ℕ) (hp : 0 < p) (z : ℍ) :
    deltaP p hp z = ModularForm.discriminant (dil p (Nat.cast_ne_zero.mpr hp.ne') • z) := by
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  change (p : ℂ) ^ (-(11 : ℤ)) * (ModularForm.discriminant ∣[(12 : ℤ)]
    dil (p : ℝ) hpR.ne') z = _
  rw [dil_slash _ hpR]
  simp [zpow_neg, ← mul_assoc, hpC]

private lemma qParam_dil (p : ℝ) (hp : 0 < p) (h : ℝ) (z : ℍ) :
    Function.Periodic.qParam h (dil p hp.ne' • z : ℍ) =
      Function.Periodic.qParam (h / p) z := by
  rw [dil_apply p hp, Function.Periodic.qParam, Function.Periodic.qParam]
  congr 1
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

private lemma deltaP_qExpansion (p : ℕ) (hp : 0 < p) :
    qExpansion 1 (deltaP p hp) =
      PowerSeries.expand p hp.ne' (qExpansion 1 ModularForm.discriminant) := by
  letI : Fact (IsCusp OnePoint.infty (Level p)) :=
    ⟨(Level p).isCusp_of_mem_strictPeriods one_pos (gamma0_period p)⟩
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  apply qExpansion_rescale_aux one_pos p hp.ne'
    (ModularFormClass.analyticAt_cuspFunction_zero _ one_pos (gamma0_period p))
  intro z
  rw [deltaP_apply]
  have h := ModularForm.hasSum_qExpansion (f := CuspForm.discriminant) one_pos
    one_mem_strictPeriods_SL (dil (p : ℝ) hpR.ne' • z)
  rw [qParam_dil _ hpR] at h
  have hw : (1 : ℝ) / p * p = 1 := div_mul_cancel₀ _ hpR.ne'
  rw [qParam_mul_width _ p hp.ne' z, hw] at h
  simpa [smul_eq_mul] using h

private def cuspS {p : ℕ} {w : ℤ} (f : ModularForm (Level p) w) :
    ModularForm (OtherLevel p) w :=
  ModularForm.translate f (mapGL ℝ S)

private theorem coe_cuspS {p : ℕ} {w : ℤ} (f : ModularForm (Level p) w) :
    (⇑(cuspS f)) = ⇑f ∣[w] S := rfl

private theorem coe_S_action (z : ℍ) : ((S • z : ℍ) : ℂ) = -1 / z := by
  rw [ModularGroup.sl_moeb, coe_smul_of_det_pos (by simp)]
  simp [num, denom, ModularGroup.coe_S, mapGL_coe_matrix]

private theorem dil_S (p : ℝ) (hp : 0 < p) (z : ℍ) :
    dil p hp.ne' • (S • z) = S • (dil p⁻¹ (inv_pos.mpr hp).ne' • z) := by
  apply UpperHalfPlane.ext
  rw [dil_apply p hp, coe_S_action, coe_S_action, dil_apply _ (inv_pos.mpr hp)]
  simp only [Complex.ofReal_inv, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

private theorem deltaP_slash_S (p : ℕ) (hp : 0 < p) :
    ⇑(cuspS (deltaP p hp)) = ((p : ℂ) ^ (-(12 : ℤ))) •
      (fun z ↦ ModularForm.discriminant (dil (p : ℝ)⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr hp)).ne' • z)) := by
  funext z
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  rw [coe_cuspS, ModularForm.SL_slash_apply, ModularGroup.denom_S, deltaP_apply, dil_S _ hpR]
  have h := congrFun ModularForm.discriminant_S_invariant
    (dil (p : ℝ)⁻¹ (inv_pos.mpr hpR).ne' • z)
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_S, dil_apply _ (inv_pos.mpr hpR)] at h
  rw [Complex.ofReal_inv, mul_zpow, inv_zpow, ← zpow_neg] at h
  push_cast at h
  change _ = (p : ℂ) ^ (-(12 : ℤ)) *
    ModularForm.discriminant (dil (p : ℝ)⁻¹ (inv_pos.mpr hpR).ne' • z)
  rw [← h]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have he : (p : ℂ) ^ (-12 : ℤ) * (p : ℂ) ^ (12 : ℤ) = 1 := by
    rw [← zpow_add₀ hpC]
    norm_num
  rw [mul_left_comm ((p : ℂ) ^ (-12 : ℤ)), ← mul_assoc ((p : ℂ) ^ (-12 : ℤ)), he, one_mul]

private theorem deltaP_otherExpansion (p : ℕ) (hp : 0 < p) :
    qExpansion (p : ℝ) (cuspS (deltaP p hp)) =
      ((p : ℂ) ^ (-(12 : ℤ))) • qExpansion 1 ModularForm.discriminant := by
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  let f := cuspS (deltaP p hp)
  ext n
  symm
  change (PowerSeries.coeff n) (((p : ℂ) ^ (-(12 : ℤ))) •
    qExpansion 1 ModularForm.discriminant) = (PowerSeries.coeff n) (qExpansion (p : ℝ) f)
  refine ModularFormClass.qExpansion_coeff_unique hpR (other_period p) (f := f)
    (c := fun m ↦ PowerSeries.coeff m
      (((p : ℂ) ^ (-(12 : ℤ))) • qExpansion 1 ModularForm.discriminant)) ?_ n
  intro z
  rw [show f z = ((p : ℂ) ^ (-(12 : ℤ))) * ModularForm.discriminant
    (dil (p : ℝ)⁻¹ (inv_pos.mpr hpR).ne' • z) from congrFun (deltaP_slash_S p hp) z]
  have h := ModularForm.hasSum_qExpansion (f := CuspForm.discriminant) one_pos
    one_mem_strictPeriods_SL (dil (p : ℝ)⁻¹ (inv_pos.mpr hpR).ne' • z)
  rw [qParam_dil _ (inv_pos.mpr hpR), div_inv_eq_mul, one_mul] at h
  simpa [smul_eq_mul, mul_assoc] using h.mul_left ((p : ℂ) ^ (-(12 : ℤ)))

private theorem cusp_factor {h : ℝ} {f : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction h f) 0) (n : ℕ)
    (hz : ∀ j < n, (qExpansion h f).coeff j = 0) :
    ∃ H : ℂ → ℂ, ContinuousAt H 0 ∧ H 0 = (qExpansion h f).coeff n ∧
      ∀ᶠ z in 𝓝 0, cuspFunction h f z = z ^ n * H z := by
  obtain ⟨F, hF, hEq⟩ := hf.exists_eventuallyEq_sum_add_pow_mul (n + 1)
  let a := (qExpansion h f).coeff n
  refine ⟨fun z ↦ a + z * F z, by fun_prop, by simp [a], ?_⟩
  filter_upwards [hEq] with z hz'
  have ht (j : ℕ) : (z ^ j / (j.factorial : ℂ)) • iteratedDeriv j (cuspFunction h f) 0 =
      z ^ j * (qExpansion h f).coeff j := by
    rw [qExpansion_coeff, smul_eq_mul, div_eq_mul_inv, mul_assoc]
  simp_rw [ht] at hz'
  rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun j hj ↦ by rw [hz j
    (Finset.mem_range.mp hj), mul_zero]), zero_add, smul_eq_mul, pow_succ] at hz'
  rw [hz', mul_add, mul_assoc]

private theorem cusp_quotient_bounded {h : ℝ} {f g : ℍ → ℂ} (hh : 0 < h)
    (hfper : Function.Periodic (f ∘ ofComplex) h)
    (hgper : Function.Periodic (g ∘ ofComplex) h)
    (hf : AnalyticAt ℂ (cuspFunction h f) 0) (hg : AnalyticAt ℂ (cuspFunction h g) 0)
    (n : ℕ) (hzf : ∀ j < n, (qExpansion h f).coeff j = 0)
    (hzg : ∀ j < n, (qExpansion h g).coeff j = 0)
    (hn : (qExpansion h g).coeff n ≠ 0) :
    IsBoundedAtImInfty (fun z ↦ f z / g z) := by
  obtain ⟨F, hF, _, hf'⟩ := cusp_factor hf n hzf
  obtain ⟨G, hG, hG₀, hg'⟩ := cusp_factor hg n hzg
  have hq := qParam_tendsto_atImInfty hh
  have ht : Tendsto (fun z ↦ F (Function.Periodic.qParam h (z : ℍ)) /
      G (Function.Periodic.qParam h z)) atImInfty (𝓝 (F 0 / G 0)) :=
    (hF.div hG (hG₀ ▸ hn)).tendsto.comp hq
  refine (ht.congr' ?_).isBigO_one (F := ℝ)
  filter_upwards [hq.eventually hf', hq.eventually hg'] with z hzF hzG
  rw [eq_cuspFunction z hh.ne' hfper] at hzF
  rw [eq_cuspFunction z hh.ne' hgper] at hzG
  rw [hzF, hzG, mul_div_mul_left _ _ (pow_ne_zero _ (Function.Periodic.qParam_ne_zero _))]


open HahnSeries Filter UpperHalfPlane ModularGroup Matrix.SpecialLinearGroup
open scoped ModularForm Manifold Topology


private abbrev CSeries := LaurentSeries ℂ

private abbrev cuspEll (f : PowerSeries ℂ) : CSeries := HahnSeries.ofPowerSeries ℤ ℂ f

private def cuspExpansionPair {p : ℕ} {w : ℤ} (f : ModularForm (Level p) w) :
    CSeries × CSeries :=
  (cuspEll (qExpansion 1 f), cuspEll (qExpansion p (cuspS f)))

private theorem cuspS_mul {p : ℕ} {a b : ℤ} (f : ModularForm (Level p) a)
    (g : ModularForm (Level p) b) :
    cuspS (f.mul g) = (cuspS f).mul (cuspS g) := by
  ext z
  exact congrFun (by
    simp only [coe_cuspS, ModularForm.coe_mul, ModularForm.mul_slash_SL2]) z

private theorem cuspS_add {p : ℕ} {a : ℤ} (f g : ModularForm (Level p) a) :
    cuspS (f + g) = cuspS f + cuspS g := by
  ext z
  simp only [← DFunLike.coe_fn_eq, coe_cuspS, ModularForm.coe_add,
    SlashAction.add_slash, Pi.add_apply]

private theorem cuspS_mcast {p : ℕ} {a b : ℤ} (h : a = b)
    (f : ModularForm (Level p) a) :
    cuspS (f.mcast h) = (cuspS f).mcast h := by
  subst b
  rfl

private theorem cuspS_const {p : ℕ} (a : ℂ) :
    cuspS (a • (1 : ModularForm (Level p) 0)) = a • (1 : ModularForm (OtherLevel p) 0) := by
  apply DFunLike.coe_injective
  funext z
  rw [coe_cuspS, ModularForm.SL_slash_apply]
  simp

private theorem cuspPair_mul {p : ℕ} (hp : 0 < p) {a b : ℤ}
    (f : ModularForm (Level p) a) (g : ModularForm (Level p) b) :
    cuspExpansionPair (f.mul g) = cuspExpansionPair f * cuspExpansionPair g := by
  unfold cuspExpansionPair
  rw [cuspS_mul, ModularForm.qExpansion_mul one_pos (gamma0_period p),
    ModularForm.qExpansion_mul (Nat.cast_pos.mpr hp) (other_period p)]
  simp only [map_mul, Prod.mk_mul_mk]

private theorem cuspPair_add {p : ℕ} (hp : 0 < p) {a : ℤ}
    (f g : ModularForm (Level p) a) :
    cuspExpansionPair (f + g) = cuspExpansionPair f + cuspExpansionPair g := by
  unfold cuspExpansionPair
  rw [cuspS_add]
  simp only [ModularForm.coe_add]
  rw [ModularForm.qExpansion_add one_pos (gamma0_period p),
    ModularForm.qExpansion_add (Nat.cast_pos.mpr hp) (other_period p)]
  simp only [map_add, Prod.mk_add_mk]

private theorem cuspPair_mcast {p : ℕ} {a b : ℤ} (h : a = b)
    (f : ModularForm (Level p) a) :
    cuspExpansionPair (f.mcast h) = cuspExpansionPair f := by
  subst b
  rfl

private theorem cuspPair_const {p : ℕ} (hp : 0 < p) (a : ℂ) :
    cuspExpansionPair (a • (1 : ModularForm (Level p) 0)) =
      algebraMap ℂ (CSeries × CSeries) a := by
  unfold cuspExpansionPair
  rw [cuspS_const]
  simp only [FunLike.coe_smul]
  rw [ModularForm.qExpansion_smul one_pos (gamma0_period p),
    ModularForm.qExpansion_smul (Nat.cast_pos.mpr hp) (other_period p)]
  simp only [ModularForm.qExpansion_one]
  ext <;> simp [Algebra.smul_def, LaurentSeries.algebraMap_apply]

private def cuspD (p : ℕ) : ModularForm (Level p) 12 :=
  restrictLevel (by
    rintro _ ⟨γ, _, rfl⟩
    exact ⟨γ, rfl⟩) (CuspForm.discriminant : ModularForm 𝒮ℒ 12)

private theorem cuspD_ne_zero (p : ℕ) (z : ℍ) : cuspD p z ≠ 0 :=
  ModularForm.discriminant_ne_zero z

private theorem cuspS_D_ne_zero (p : ℕ) (z : ℍ) : cuspS (cuspD p) z ≠ 0 := by
  change (⇑(cuspS (cuspD p))) z ≠ 0
  rw [coe_cuspS, ModularForm.SL_slash_apply, ModularGroup.denom_S]
  exact mul_ne_zero (cuspD_ne_zero p _) (zpow_ne_zero _ (UpperHalfPlane.ne_zero z))

private def cuspDpow (p n : ℕ) : ModularForm (Level p) (12 * (n : ℤ)) :=
  (cuspD p).pow n |>.mcast (mul_comm _ _)

private theorem cuspPair_Dpow {p : ℕ} (hp : 0 < p) (n : ℕ) :
    cuspExpansionPair (cuspDpow p n) = cuspExpansionPair (cuspD p) ^ n := by
  unfold cuspDpow
  rw [cuspPair_mcast]
  induction n with
  | zero =>
    rw [pow_zero]
    change cuspExpansionPair ((1 : ModularForm (Level p) 0).mcast (by simp : 0 = (0 : ℕ) * (12 : ℤ))) = _
    rw [cuspPair_mcast]
    simpa only [one_smul, map_one] using cuspPair_const (p := p) hp 1
  | succ n ih =>
    change cuspExpansionPair ((((cuspD p).pow n).mul (cuspD p)).mcast (by push_cast; ring : (n : ℤ) * 12 + 12 = ((n + 1 : ℕ) : ℤ) * 12)) = _
    rw [cuspPair_mcast, cuspPair_mul hp, ih, pow_succ]

private theorem cuspPair_D_isUnit {p : ℕ} (hp : 0 < p) :
    IsUnit (cuspExpansionPair (cuspD p)) := by
  rw [Prod.isUnit_iff]
  constructor <;> apply isUnit_iff_ne_zero.mpr
  · change cuspEll (qExpansion 1 (cuspD p)) ≠ 0
    intro h
    have he : qExpansion 1 (cuspD p) = 0 := by
        apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
        rw [map_zero]
        exact h
    have := (ModularForm.qExpansion_eq_zero_iff one_pos (gamma0_period p) _).mp he
    exact cuspD_ne_zero p UpperHalfPlane.I (by rw [this]; rfl)
  · change cuspEll (qExpansion p (cuspS (cuspD p))) ≠ 0
    intro h
    have he : qExpansion p (cuspS (cuspD p)) = 0 := by
        apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
        rw [map_zero]
        exact h
    have := (ModularForm.qExpansion_eq_zero_iff (Nat.cast_pos.mpr hp) (other_period p) _).mp he
    exact cuspS_D_ne_zero p UpperHalfPlane.I (by rw [this]; rfl)

private def cuspQuotient {p n : ℕ} (f : ModularForm (Level p) (12 * (n : ℤ))) :
    CSeries × CSeries :=
  cuspExpansionPair f / cuspExpansionPair (cuspD p) ^ n

private def cuspQuotientAlgebra (p : ℕ) (hp : 0 < p) :
    Subalgebra ℂ (CSeries × CSeries) where
  carrier := {x | ∃ n : ℕ, ∃ f : ModularForm (Level p) (12 * (n : ℤ)), x = cuspQuotient f}
  algebraMap_mem' a := by
    refine ⟨0, (a • (1 : ModularForm (Level p) 0)).mcast (by simp), ?_⟩
    rw [cuspQuotient, pow_zero, div_one, cuspPair_mcast, cuspPair_const hp]
  zero_mem' := by
    refine ⟨0, 0, ?_⟩
    rw [cuspQuotient, pow_zero, div_one]
    ext <;> simp [cuspExpansionPair, cuspS, ModularForm.coe_translate, qExpansion_zero]
  one_mem' := by
    refine ⟨0, (1 : ModularForm (Level p) 0).mcast (by simp), ?_⟩
    rw [cuspQuotient, pow_zero, div_one, cuspPair_mcast]
    simpa only [one_smul, map_one] using (cuspPair_const (p := p) hp 1).symm
  mul_mem' := by
    rintro _ _ ⟨n, f, rfl⟩ ⟨m, g, rfl⟩
    refine ⟨n + m, (f.mul g).mcast (by push_cast; ring), ?_⟩
    rw [cuspQuotient, cuspQuotient, cuspQuotient, cuspPair_mcast, cuspPair_mul hp,
      _root_.pow_add, mul_div_mul_comm]
  add_mem' := by
    rintro _ _ ⟨n, f, rfl⟩ ⟨m, g, rfl⟩
    let f' := (f.mul (cuspDpow p m)).mcast (by push_cast; ring :
      12 * (n : ℤ) + 12 * (m : ℤ) = 12 * ((n + m : ℕ) : ℤ))
    let g' := (g.mul (cuspDpow p n)).mcast (by push_cast; ring :
      12 * (m : ℤ) + 12 * (n : ℤ) = 12 * ((n + m : ℕ) : ℤ))
    refine ⟨n + m, f' + g', ?_⟩
    rw [cuspQuotient, cuspQuotient, cuspQuotient, cuspPair_add hp]
    simp only [f', g', cuspPair_mcast, cuspPair_mul hp, cuspPair_Dpow hp, _root_.pow_add]
    obtain ⟨h₁, h₂⟩ := Prod.isUnit_iff.mp (cuspPair_D_isUnit hp)
    have h₁' := isUnit_iff_ne_zero.mp h₁
    have h₂' := isUnit_iff_ne_zero.mp h₂
    have fst_pow (k : ℕ) : ((cuspExpansionPair (cuspD p)) ^ k).1 =
        (cuspExpansionPair (cuspD p)).1 ^ k :=
      map_pow (RingHom.fst CSeries CSeries) _ _
    have snd_pow (k : ℕ) : ((cuspExpansionPair (cuspD p)) ^ k).2 =
        (cuspExpansionPair (cuspD p)).2 ^ k :=
      map_pow (RingHom.snd CSeries CSeries) _ _
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_div, Prod.fst_mul, fst_pow]
      simpa only [mul_comm ((cuspExpansionPair (cuspD p)).1 ^ n) (cuspExpansionPair g).1] using
        div_add_div (cuspExpansionPair f).1 (cuspExpansionPair g).1
          (pow_ne_zero n h₁') (pow_ne_zero m h₁')
    · simp only [Prod.snd_add, Prod.snd_div, Prod.snd_mul, snd_pow]
      simpa only [mul_comm ((cuspExpansionPair (cuspD p)).2 ^ n) (cuspExpansionPair g).2] using
        div_add_div (cuspExpansionPair f).2 (cuspExpansionPair g).2
          (pow_ne_zero n h₂') (pow_ne_zero m h₂')

private theorem cuspQuotient_bounded {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetPlusMinusOne]
    {h : ℝ} (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) {w : ℤ}
    (f g : ModularForm Γ w) (hg : ∀ z : ℍ, g z ≠ 0)
    (ho : 0 ≤ (ell (qExpansion h f) / ell (qExpansion h g)).order) :
    IsBoundedAtImInfty (fun z ↦ f z / g z) := by
  let a := ell (qExpansion h f)
  let b := ell (qExpansion h g)
  have hb : b ≠ 0 := by
    intro h
    have he : qExpansion _ g = 0 := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by rw [map_zero]; exact h)
    have hg0 := (ModularForm.qExpansion_eq_zero_iff hh hΓ _).mp he
    exact hg UpperHalfPlane.I (by rw [hg0]; rfl)
  let n := b.order.toNat
  have hn : (n : ℤ) = b.order := Int.toNat_of_nonneg (ell_order_nonneg _)
  have hbelow (u : PowerSeries ℂ) (hu : (ell u) = 0 ∨ b.order ≤ (ell u).order)
      (j : ℕ) (hj : j < n) : u.coeff j = 0 := by
    rw [← LaurentSeries.coeff_coe_powerSeries]
    rcases hu with hu | hu
    · simp [hu]
    apply HahnSeries.coeff_eq_zero_of_lt_order
    have hj' : (j : ℤ) < (n : ℤ) := by exact_mod_cast hj
    exact (hn ▸ hj').trans_le hu
  have hlc : (qExpansion h g).coeff n ≠ 0 := by
    rw [← LaurentSeries.coeff_coe_powerSeries, hn, ← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr hb
  apply cusp_quotient_bounded hh
    (SlashInvariantFormClass.periodic_comp_ofComplex f hΓ)
    (SlashInvariantFormClass.periodic_comp_ofComplex g hΓ)
    (ModularFormClass.analyticAt_cuspFunction_zero f hh hΓ)
    (ModularFormClass.analyticAt_cuspFunction_zero g hh hΓ) n _ _ hlc
  · apply hbelow
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      change 0 ≤ (a / b).order at ho
      rw [div_eq_mul_inv, HahnSeries.order_mul ha (inv_ne_zero hb), laurent_order_inv hb] at ho
      dsimp only [a] at ho
      omega
  · exact hbelow _ (Or.inr le_rfl)

private theorem cuspDpow_ne_zero (p k : ℕ) (z : ℍ) : cuspDpow p k z ≠ 0 := by
  simpa [cuspDpow, ModularForm.mcast_apply, ← DFunLike.coe_fn_eq] using
    pow_ne_zero k (cuspD_ne_zero p z)

private theorem cuspS_ne_zero {p : ℕ} {w : ℤ} {f : ModularForm (Level p) w}
    (hf : ∀ z : ℍ, f z ≠ 0) (z : ℍ) : cuspS f z ≠ 0 := by
  change (⇑(cuspS f)) z ≠ 0
  rw [coe_cuspS, ModularForm.SL_slash_apply, ModularGroup.denom_S]
  exact mul_ne_zero (hf _) (zpow_ne_zero _ (UpperHalfPlane.ne_zero z))

private theorem cuspQuotient_regular_constant (p : ℕ) [Fact p.Prime]
    (hp : 0 < p) (x : CSeries × CSeries) (hx : x ∈ cuspQuotientAlgebra p hp)
    (h₁ : 0 ≤ x.1.order) (h₂ : 0 ≤ x.2.order) :
    ∃ a : ℂ, x = algebraMap ℂ (CSeries × CSeries) a := by
  obtain ⟨n, f, rfl⟩ := hx
  let g := cuspDpow p n
  let F (z : ℍ) := f z / g z
  have hg : ∀ z : ℍ, g z ≠ 0 := cuspDpow_ne_zero p n
  have hF : MDiff F := by
    intro z
    apply UpperHalfPlane.mdifferentiableAt_iff.mpr
    have hf := UpperHalfPlane.mdifferentiableAt_iff.mp (f.holo' z)
    have hg' := UpperHalfPlane.mdifferentiableAt_iff.mp (g.holo' z)
    exact hf.div hg' (by simpa using hg z)
  have hs (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 p) :
      F ∣[(0 : ℤ)] γ = F := by
    have hγ' : mapGL ℝ γ ∈ Level p := ⟨γ, hγ, rfl⟩
    funext z
    rw [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one]
    change f (γ • z) / g (γ • z) = f z / g z
    have hf' := SlashInvariantForm.slash_action_eqn'' f hγ' z
    have hg' := SlashInvariantForm.slash_action_eqn'' g hγ' z
    rw [ModularGroup.sl_moeb γ z]
    change f (mapGL ℝ γ • z) / g (mapGL ℝ γ • z) = f z / g z
    rw [hf', hg', mul_div_mul_left _ _
      (zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ _))]
  have hin : IsBoundedAtImInfty F := by
    apply cuspQuotient_bounded one_pos (gamma0_period p) f g hg
    rw [show (ell (qExpansion 1 g)) = (cuspExpansionPair (cuspD p) ^ n).1 from
      congrArg Prod.fst (cuspPair_Dpow hp n)]
    exact h₁
  have hout : IsBoundedAtImInfty (F ∣[(0 : ℤ)] S) := by
    have he : F ∣[(0 : ℤ)] S = fun z ↦ cuspS f z / cuspS g z := by
      funext z
      simp only [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one, F]
      change _ = (⇑(cuspS f)) z / (⇑(cuspS g)) z
      rw [coe_cuspS, coe_cuspS, ModularForm.SL_slash_apply, ModularForm.SL_slash_apply,
        ModularGroup.denom_S, mul_div_mul_right _ _ (zpow_ne_zero _ (UpperHalfPlane.ne_zero z))]
    rw [he]
    apply cuspQuotient_bounded (Nat.cast_pos.mpr hp) (other_period p) (cuspS f) (cuspS g)
      (cuspS_ne_zero hg)
    rw [show (ell (qExpansion (p : ℝ) (cuspS g))) = (cuspExpansionPair (cuspD p) ^ n).2 from
      congrArg Prod.snd (cuspPair_Dpow hp n)]
    exact h₂
  obtain ⟨a, ha⟩ := regular_two_cusps_constant p F hF hs hin hout
  have hfg : f = a • g := by
    apply DFunLike.coe_injective
    funext z
    have h := congrFun ha z
    exact (div_eq_iff (hg z)).mp h
  have hsm : cuspExpansionPair (a • g) = algebraMap ℂ (CSeries × CSeries) a *
      cuspExpansionPair g := by
    have hmul : a • g = ((a • (1 : ModularForm (Level p) 0)).mul g).mcast (zero_add _) := by
      apply DFunLike.coe_injective
      funext z
      simp [FunLike.coe_smul]
    rw [hmul, cuspPair_mcast, cuspPair_mul hp, cuspPair_const hp]
  refine ⟨a, ?_⟩
  rw [cuspQuotient, hfg, hsm, cuspPair_Dpow hp, mul_div_assoc]
  rw [((cuspPair_D_isUnit hp).pow n).div_self, mul_one]

end

section
open OMA.S_mo_124243 UpperHalfPlane Filter
open PowerSeries HahnSeries
open scoped Polynomial BigOperators MatrixGroups Topology

open PowerSeries HahnSeries
open scoped Polynomial MatrixGroups ModularForm Manifold
open ModularGroup Matrix.SpecialLinearGroup

private theorem deltaSeries_zero : deltaSeries.constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [deltaSeries, Polynomial.constantCoeff_apply]

private theorem deltaSeries_one : deltaSeries.coeff 1 = 1 := by
  simp only [deltaSeries, PowerSeries.coeff_mk]
  rw [mul_comm, show (1 : ℕ) = 0 + 1 by rfl, Polynomial.coeff_mul_X,
    ← Polynomial.constantCoeff_apply]
  have hX : Polynomial.constantCoeff (Polynomial.X : Polynomial ℤ) = 0 := by
    simp [Polynomial.constantCoeff_apply]
  simp [← Polynomial.constantCoeff_apply, hX]

private def deltaUnitInt : PowerSeries ℤ := PowerSeries.mk fun n ↦ deltaSeries.coeff (n + 1)

private theorem deltaUnitInt_const : deltaUnitInt.constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simpa [deltaUnitInt] using deltaSeries_one

private theorem deltaSeries_factor : deltaSeries = X * deltaUnitInt := by
  simpa only [deltaUnitInt, deltaSeries_zero, map_zero, add_zero] using
    deltaSeries.eq_X_mul_shift_add_const

private def deltaUnitInv : PowerSeries ℤ := deltaUnitInt.invOfUnit 1

private theorem deltaUnit_mul_inv : deltaUnitInt * deltaUnitInv = 1 :=
  PowerSeries.mul_invOfUnit _ 1 deltaUnitInt_const

private theorem deltaUnitInv_const : deltaUnitInv.constantCoeff = 1 := by
  have h := congrArg (PowerSeries.constantCoeff (R := ℤ)) deltaUnit_mul_inv
  simpa only [map_mul, map_one, deltaUnitInt_const, one_mul] using h

private def coordinateUnit (p : ℕ) (hp : p ≠ 0) : PowerSeries ℤ :=
  PowerSeries.expand p hp deltaUnitInt * deltaUnitInv

private theorem coordinateUnit_const (p : ℕ) (hp : p ≠ 0) :
    (coordinateUnit p hp).constantCoeff = 1 := by
  simp [coordinateUnit, deltaUnitInv_const, deltaUnitInt_const, PowerSeries.constantCoeff_expand]

private abbrev complexSeries := PowerSeries.map (Int.castRingHom ℂ)

private theorem levelOne_cuspPair {p : ℕ} (hp : 0 < p) {w : ℤ}
    (f : ModularForm (Level p) w) (f₀ : ModularForm 𝒮ℒ w) (hf : (f₀ : ℍ → ℂ) = f) :
    cuspExpansionPair f =
      (ell (qExpansion 1 f₀), ell (PowerSeries.expand p hp.ne' (qExpansion 1 f₀))) := by
  have hS : (⇑(cuspS f) : ℍ → ℂ) = f₀ := by
    rw [coe_cuspS, ← hf]
    exact f₀.slash_action_eq' _ ⟨S, rfl⟩
  apply Prod.ext
  · exact congrArg (fun F : ℍ → ℂ ↦ ell (qExpansion 1 F)) hf.symm
  · change ell (qExpansion (p : ℝ) (cuspS f)) = _
    rw [hS]
    congr 1
    rw [← one_mul (p : ℝ)]
    apply qExpansion_rescale one_pos
    · exact SlashInvariantFormClass.periodic_comp_ofComplex f₀ one_mem_strictPeriods_SL
    · exact f₀.holo'
    · exact ModularFormClass.bdd_at_infty f₀
    · rw [← hS]
      simpa only [one_mul] using SlashInvariantFormClass.periodic_comp_ofComplex (cuspS f) (other_period p)

private abbrev cuspComplexDelta := complexSeries deltaSeries

private theorem cuspD_pair (p : ℕ) (hp : 0 < p) :
    cuspExpansionPair (cuspD p) =
      (ell cuspComplexDelta, ell (PowerSeries.expand p hp.ne' cuspComplexDelta)) := by
  rw [levelOne_cuspPair hp (cuspD p) (CuspForm.discriminant : ModularForm 𝒮ℒ 12) rfl]
  have h : cuspComplexDelta = qExpansion 1 (CuspForm.discriminant : ModularForm 𝒮ℒ 12) := delta_series_complex
  rw [h]

private def cuspCoordinate (p : ℕ) (hp : 0 < p) : CSeries × CSeries :=
  cuspQuotient ((deltaP p hp).mcast (by norm_num : (12 : ℤ) = 12 * ((1 : ℕ) : ℤ)))

private theorem cuspCoordinate_mem (p : ℕ) (hp : 0 < p) :
    cuspCoordinate p hp ∈ cuspQuotientAlgebra p hp := ⟨1, _, rfl⟩

private theorem ell_lx_ne_zero (K : Type*) [Field K] : lx K ≠ 0 :=
  HahnSeries.single_ne_zero one_ne_zero

private theorem ell_monomial_unit {K : Type*} [Field K] (d : ℕ) (u : PowerSeries K)
    (hu : u.constantCoeff = 1) :
    ell (X ^ d * u) ≠ 0 ∧ (ell (X ^ d * u)).order = (d : ℤ) ∧
      (ell (X ^ d * u)).leadingCoeff = 1 := by
  have h : ell u ≠ 0 := by
    exact HahnSeries.leadingCoeff_ne_zero.mp (by rw [(ell_constant u (by simp [hu])).2, hu]; exact one_ne_zero)
  change (HahnSeries.ofPowerSeries ℤ K (X ^ d * u)) ≠ 0 ∧ _ ∧ _
  rw [map_mul, map_pow, HahnSeries.ofPowerSeries_X]
  change lx K ^ d * ell u ≠ 0 ∧ _ ∧ _
  simp only [map_mul, map_pow, HahnSeries.ofPowerSeries_X]
  refine ⟨mul_ne_zero (pow_ne_zero _ (ell_lx_ne_zero K)) h, ?_, ?_⟩
  · rw [HahnSeries.order_mul (pow_ne_zero _ (ell_lx_ne_zero K)) h,
      (ell_constant u (by simp [hu])).1, add_zero]
    simp [lx]
  · rw [HahnSeries.leadingCoeff_mul, (ell_constant u (by simp [hu])).2, hu, mul_one]
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ, HahnSeries.leadingCoeff_mul, ih]; simp [lx, HahnSeries.leadingCoeff_of_single]

private theorem cuspDelta_specs (p : ℕ) (hp : 0 < p) :
    (ell cuspComplexDelta).order = 1 ∧ (ell cuspComplexDelta).leadingCoeff = 1 ∧
    (ell (PowerSeries.expand p hp.ne' cuspComplexDelta)).order = (p : ℤ) ∧
      (ell (PowerSeries.expand p hp.ne' cuspComplexDelta)).leadingCoeff = 1 := by
  have hD : (complexSeries deltaUnitInt).constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, deltaUnitInt_const, map_one]
  have hE : (PowerSeries.expand p hp.ne' (complexSeries deltaUnitInt)).constantCoeff = 1 := by
    rwa [PowerSeries.constantCoeff_expand]
  have h₁ := ell_monomial_unit 1 (complexSeries deltaUnitInt) hD
  have h₂ := ell_monomial_unit p _ hE
  have h₃ : cuspComplexDelta = X * complexSeries deltaUnitInt := by
    change complexSeries deltaSeries = _
    rw [deltaSeries_factor, map_mul, PowerSeries.map_X]
  rw [h₃, map_mul, PowerSeries.expand_X]
  simp only [pow_one] at h₁
  exact ⟨h₁.2.1, h₁.2.2, h₂.2.1, h₂.2.2⟩

private theorem cuspCoordinate_pair (p : ℕ) (hp : 0 < p) :
    cuspCoordinate p hp =
      (ell (PowerSeries.expand p hp.ne' cuspComplexDelta) / ell cuspComplexDelta,
        (algebraMap ℂ CSeries ((p : ℂ) ^ (-(12 : ℤ))) * ell cuspComplexDelta) /
          ell (PowerSeries.expand p hp.ne' cuspComplexDelta)) := by
  unfold cuspCoordinate cuspQuotient
  rw [pow_one, cuspPair_mcast, cuspD_pair p hp]
  have h : qExpansion 1 ModularForm.discriminant = cuspComplexDelta := delta_series_complex.symm
  apply Prod.ext
  · change ell (qExpansion 1 (deltaP p hp)) / _ = _
    rw [deltaP_qExpansion, h]
  · change ell (qExpansion (p : ℝ) (cuspS (deltaP p hp))) / _ = _
    rw [deltaP_otherExpansion, h, Algebra.smul_def]
    change (HahnSeries.ofPowerSeries ℤ ℂ) (_ * _) / _ = _
    rw [map_mul, PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      LaurentSeries.algebraMap_apply]
    rfl

private theorem cuspCoordinate_first (p : ℕ) (hp : 0 < p) (hp₁ : 1 ≤ p) :
    (cuspCoordinate p hp).1 = ell (complexSeries (X ^ (p - 1) * coordinateUnit p hp.ne')) := by
  rw [cuspCoordinate_pair]
  change ell (PowerSeries.expand p hp.ne' cuspComplexDelta) / ell cuspComplexDelta = _
  have hD : cuspComplexDelta = X * complexSeries deltaUnitInt := by
    change complexSeries deltaSeries = _
    rw [deltaSeries_factor, map_mul, PowerSeries.map_X]
  have h₀ : ell cuspComplexDelta ≠ 0 :=
    HahnSeries.leadingCoeff_ne_zero.mp (by rw [(cuspDelta_specs p hp).2.1]; exact one_ne_zero)
  apply (div_eq_iff h₀).2
  change ell (PowerSeries.expand p hp.ne' (complexSeries deltaSeries)) =
    ell (complexSeries (X ^ (p - 1) * coordinateUnit p hp.ne')) * ell (complexSeries deltaSeries)
  rw [← map_mul, ← PowerSeries.map_expand, ← map_mul]
  congr 2
  rw [deltaSeries_factor, map_mul, PowerSeries.expand_X, coordinateUnit]
  have hpow : (X : PowerSeries ℤ) ^ p = X ^ (p - 1) * X := by
    rw [← pow_succ, Nat.sub_add_cancel hp₁]
  rw [hpow]
  calc
    _ = X ^ (p - 1) * (PowerSeries.expand p hp.ne' deltaUnitInt) * X *
      (deltaUnitInt * deltaUnitInv) := by rw [deltaUnit_mul_inv, mul_one]; ring
    _ = _ := by ring

private theorem cuspCoordinate_second (p : ℕ) (hp : 0 < p) :
    (cuspCoordinate p hp).2 =
      algebraMap ℂ CSeries ((p : ℂ) ^ (-(12 : ℤ))) / (cuspCoordinate p hp).1 := by
  rw [cuspCoordinate_pair]
  change _ = _ / (ell (PowerSeries.expand p hp.ne' cuspComplexDelta) / ell cuspComplexDelta)
  rw [div_div_eq_mul_div]

private def complexPowerEmbedding : PowerSeries ℂ →ₐ[ℂ] CSeries where
  toRingHom := HahnSeries.ofPowerSeries ℤ ℂ
  commutes' a := by
    change ell (algebraMap ℂ (PowerSeries ℂ) a) = algebraMap ℂ CSeries a
    rw [PowerSeries.algebraMap_apply]
    change (HahnSeries.ofPowerSeries ℤ ℂ) (PowerSeries.C a) = _
    rw [HahnSeries.ofPowerSeries_C, LaurentSeries.algebraMap_apply]

private def cuspRegularAlgebra (p : ℕ) (hp : 0 < p) :
    Subalgebra ℂ (CSeries × CSeries) :=
  cuspQuotientAlgebra p hp ⊓
    complexPowerEmbedding.range.comap (AlgHom.fst ℂ CSeries CSeries)

private theorem mem_cuspRegular {p : ℕ} {hp : 0 < p} {v : CSeries × CSeries}
    (hv : v ∈ cuspQuotientAlgebra p hp) (h : 0 ≤ v.1.order) :
    v ∈ cuspRegularAlgebra p hp :=
  ⟨hv, ell_exists_of_order_nonneg _ h⟩

private theorem cuspRegular_constant (p : ℕ) [Fact p.Prime] (hp : 0 < p)
    (x : CSeries × CSeries) (hx : x ∈ cuspRegularAlgebra p hp) (h₂ : 0 ≤ x.2.order) :
    ∃ a : ℂ, x = algebraMap ℂ (CSeries × CSeries) a := by
  obtain ⟨hx₁, H, hH⟩ := hx
  apply cuspQuotient_regular_constant p hp x hx₁ _ h₂
  change ell H = x.1 at hH
  rw [← hH]
  apply ell_order_nonneg

private theorem cuspShift_first (p : ℕ) (hp : 0 < p) (hp₁ : 1 < p)
    (k : ℕ) (f : ModularForm (Level p) (12 * (k : ℤ))) (F : PowerSeries ℤ)
    (hF : complexSeries F = qExpansion 1 f) :
    ∃ H : PowerSeries ℤ, (cuspCoordinate p hp ^ k * cuspQuotient f).1 = ell (complexSeries H) := by
  let D := ell cuspComplexDelta
  have hD : D ≠ 0 :=
    HahnSeries.leadingCoeff_ne_zero.mp (by rw [(cuspDelta_specs p hp).2.1]; exact one_ne_zero)
  let V : PowerSeries ℤ := X ^ (p - 1 - 1) * coordinateUnit p hp.ne' * deltaUnitInv
  have he : (cuspCoordinate p hp).1 / D = ell (complexSeries V) := by
    apply (div_eq_iff hD).2
    rw [cuspCoordinate_first p hp hp₁.le]
    change ell (complexSeries (X ^ (p - 1) * coordinateUnit p hp.ne')) =
      ell (complexSeries V) * ell (complexSeries deltaSeries)
    rw [← map_mul, ← map_mul]
    congr 2
    rw [deltaSeries_factor, ← Nat.sub_add_cancel (show 1 ≤ p - 1 by omega), _root_.pow_add, pow_one]
    calc
      _ = X ^ (p - 1 - 1) * (X * coordinateUnit p hp.ne') *
          (deltaUnitInt * deltaUnitInv) := by rw [deltaUnit_mul_inv, mul_one]; ring
      _ = _ := by dsimp only [V]; ring
  refine ⟨F * V ^ k, ?_⟩
  rw [cuspQuotient, cuspD_pair p hp]
  change (cuspCoordinate p hp).1 ^ k * (ell (qExpansion 1 f) / D ^ k) = _
  rw [← hF, ← mul_div_assoc, mul_comm ((cuspCoordinate p hp).1 ^ k), mul_div_assoc,
    ← div_pow, he]
  change ell (complexSeries F) * ell (complexSeries V) ^ k =
    (HahnSeries.ofPowerSeries ℤ ℂ) (complexSeries (F * V ^ k))
  simp only [map_mul, map_pow]
end

section
open OMA.S_mo_124243 UpperHalfPlane Filter
open PowerSeries HahnSeries
open scoped Polynomial BigOperators MatrixGroups Topology
private theorem integral_local_matrix (d : ℕ) [NeZero d] (F u : PowerSeries ℤ)
    (hu : u.constantCoeff = 1)
    (t : PowerSeries ℂ) (ht : t = (PowerSeries.map (Int.castRingHom ℂ)) (X ^ d * u))
    (ht₀ : t.constantCoeff = 0) (ht' : ell t ≠ 0) :
    ∃ B : Matrix (Fin d) (Fin d) (PowerSeries ℤ), ∀ j,
      ell (PowerSeries.map (Int.castRingHom ℂ) F) * lx ℂ ^ j.val =
        ∑ i, localSubstHom ht₀ ht' (ell (PowerSeries.map (Int.castRingHom ℂ) (B i j))) *
          lx ℂ ^ i.val := by
  classical
  let T := (X : PowerSeries ℤ) ^ d * u
  have hT : HasSubst T := HasSubst.of_constantCoeff_zero' (by simp [T, NeZero.ne d])
  have hc (j : Fin d) := (subst_basis d u T hu rfl (F * X ^ j.val)).exists
  choose v hv using hc
  refine ⟨fun i j ↦ v j i, ?_⟩
  intro j
  have h := congrArg ((HahnSeries.ofPowerSeries ℤ ℂ).comp
    (PowerSeries.map (Int.castRingHom ℂ))) (hv j)
  simp only [RingHom.comp_apply, map_sum, map_mul, map_pow, PowerSeries.map_X,
    HahnSeries.ofPowerSeries_X, PowerSeries.map_subst hT, ← ht] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  rw [localSubstHom_ell, mul_comm]
  have hTmap : (PowerSeries.map (Int.castRingHom ℂ)) T = t := ht.symm
  change ell (PowerSeries.map (Int.castRingHom ℂ) ((v j i).subst T)) * lx ℂ ^ i.val =
    ell ((PowerSeries.map (Int.castRingHom ℂ) (v j i)).subst t) * lx ℂ ^ i.val
  congr 2
  exact (PowerSeries.map_subst hT (v j i)).trans (by change ((v j i).map (Int.castRingHom ℂ)).subst (T.map (Int.castRingHom ℂ)) = _; rw [hTmap])

private theorem polynomial_of_integer_series (P : ℂ[X]) (f : PowerSeries ℤ)
    (h : ell (P : PowerSeries ℂ) = ell (PowerSeries.map (Int.castRingHom ℂ) f)) :
    ∃ Q : ℤ[X], Polynomial.map (Int.castRingHom ℂ) Q = P := by
  refine ⟨PowerSeries.trunc (P.natDegree + 1) f, ?_⟩
  ext n
  rw [Polynomial.coeff_map, PowerSeries.coeff_trunc]
  by_cases hn : n < P.natDegree + 1
  · rw [if_pos hn]
    have he := congrArg (PowerSeries.coeff n)
      ((HahnSeries.ofPowerSeries_injective (Γ := ℤ)) h)
    simpa only [PowerSeries.coeff_map, Polynomial.coeff_coe] using he.symm
  · rw [if_neg hn, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]


private theorem global_span {K : Type*} [Field K] {d : ℕ} (hd : 0 < d)
    (R : Subalgebra K (LaurentSeries K × LaurentSeries K))
    (t : LaurentSeries K × LaurentSeries K) (ht : t ∈ R)
    (ht₀ : t.2 ≠ 0) (hto : t.2.order = -(d : ℤ))
    (hreg : ∀ a ∈ R, 0 ≤ a.2.order → ∃ c : K, a = algebraMap K _ c) :
    ∃ b : Fin d → LaurentSeries K × LaurentSeries K, (∀ i, b i ∈ R) ∧
      (∀ i, (b i).2 ≠ 0 → (- (b i).2.order).toNat % d = i.val) ∧
      ∀ a ∈ R, ∃ f : Fin d → K[X], a = ∑ i, (Polynomial.aeval t (f i)) * b i := by
  classical
  let π : LaurentSeries K × LaurentSeries K →ₐ[K] LaurentSeries K :=
    AlgHom.snd K _ _
  have hπ : Set.InjOn π R := by
    intro a ha b hb hab
    have hzero : π (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have horder : 0 ≤ (a - b).2.order := by change 0 ≤ (π (a - b)).order; simp [hzero]
    obtain ⟨c, hc⟩ := hreg (a - b) (R.sub_mem ha hb) horder
    have he : algebraMap K (LaurentSeries K) c = 0 := by rw [← π.commutes, ← hc, hzero]
    have hc₀ := (algebraMap K (LaurentSeries K)).injective
      (he.trans (map_zero (algebraMap K (LaurentSeries K))).symm)
    exact sub_eq_zero.mp (hc.trans (by rw [hc₀, map_zero]))
  obtain ⟨b, hb, hres, hs⟩ := pole_generators (R.map π) t.2 ⟨t, ht, rfl⟩ d hd ht₀ hto
    (by
      intro a ha hao
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨c, hc⟩ := hreg a' ha' hao
      exact ⟨c, (congrArg π hc).trans (π.commutes c)⟩)
  have hb' : ∀ i, ∃ a ∈ R, π a = b i := fun i ↦ hb i
  choose v hv hv' using hb'
  refine ⟨v, hv, ?_, ?_⟩
  · intro i hi
    change (π (v i)) ≠ 0 at hi
    change (- (π (v i)).order).toNat % d = i.val
    rw [hv'] at hi ⊢
    exact hres i hi
  · intro a ha
    obtain ⟨f, hf⟩ := hs (π a) ⟨a, ha, rfl⟩
    have hmem (q : K[X]) : Polynomial.aeval t q ∈ R := by
      let x : R := ⟨t, ht⟩
      change Polynomial.aeval (R.val x) q ∈ R
      rw [Polynomial.aeval_algHom_apply]
      exact (Polynomial.aeval x q).property
    refine ⟨f, hπ ha (R.sum_mem fun i _ ↦ R.mul_mem (hmem _) (hv i)) ?_⟩
    rw [map_sum, hf]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, hv', ← Polynomial.aeval_algHom_apply π]
    rfl

set_option maxHeartbeats 600000 in
private theorem multiplication_matrix_charpoly {L : Type*} [Field L]
    (φ : L →+* L) {d : ℕ} (A : Matrix (Fin d) (Fin d) L)
    (v w : Fin d → L) (g : L)
    (hv : ∀ j, g * v j = ∑ i, φ (A i j) * v i) :
    letI : Algebra L L := φ.toAlgebra;
    letI : Module L L := Algebra.toModule;
    (∀ b : Module.Basis (Fin d) L L, (∀ i, b i = w i) →
        (∀ c : Module.Basis (Fin d) L L, (∀ i, c i = v i) →
          A.charpoly =
            (LinearMap.toMatrix b b (Algebra.lmul L L g)).charpoly)) := by
  classical
  letI : Algebra L L := φ.toAlgebra
  letI : Module L L := Algebra.toModule
  letI : SMul L L := φ.toAlgebra.toSMul
  intro b _ c hc
  letI : Module.Finite L L := Module.Finite.of_basis b
  have he : A = LinearMap.toMatrix c c (Algebra.lmul L L g) := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix_apply]
    have he' : g * c j = ∑ l, (A l j) • c l := by
      simp_rw [hc]
      exact hv j
    change A i j = c.repr (g * c j) i
    rw [he', map_sum, Finsupp.finset_sum_apply, Finset.sum_eq_single i]
    · simp [map_smul, Finsupp.single_apply]
    · intro l _ hl
      simp [map_smul, Finsupp.single_apply, Ne.symm hl]
    · simp
  rw [he, LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]

private theorem localSubstHom_scalar {K : Type*} [Field K] {t : PowerSeries K}
    (ht : t.constantCoeff = 0) (ht' : ell t ≠ 0) (a : K) :
    localSubstHom ht ht' (algebraMap K (LaurentSeries K) a) =
      algebraMap K (LaurentSeries K) a := by
  rw [LaurentSeries.algebraMap_apply, ← HahnSeries.ofPowerSeries_C]
  change localSubstHom ht ht' (ell (PowerSeries.C a)) = ell (PowerSeries.C a)
  rw [localSubstHom_ell, PowerSeries.subst_C]
  rfl

private theorem aeval_localSubst {K : Type*} [Field K] {t : PowerSeries K}
    (ht : t.constantCoeff = 0) (ht' : ell t ≠ 0) (x : LaurentSeries K) (P : K[X]) :
    localSubstHom ht ht' (Polynomial.aeval x P) =
      Polynomial.aeval (localSubstHom ht ht' x) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow, localSubstHom_scalar]

private theorem exists_global_matrix {K : Type*} [Field K] {d : ℕ} (hd : 0 < d)
    (R : Subalgebra K (LaurentSeries K × LaurentSeries K))
    (t g : LaurentSeries K × LaurentSeries K) (ht : t ∈ R) (hg : g ∈ R)
    (ht₀ : t.2 ≠ 0) (hto : t.2.order = -(d : ℤ))
    (hreg : ∀ a ∈ R, 0 ≤ a.2.order → ∃ c : K, a = algebraMap K _ c) :
    ∃ (v : Fin d → LaurentSeries K × LaurentSeries K) (M : Matrix (Fin d) (Fin d) K[X]),
      (∀ a ∈ R, ∃ f : Fin d → K[X], a = ∑ i, (Polynomial.aeval t (f i)) * v i) ∧
      ∀ j, g * v j = ∑ i, (Polynomial.aeval t (M i j)) * v i := by
  obtain ⟨v, hv, _, hspan⟩ := global_span hd R t ht ht₀ hto hreg
  choose f hf using fun j ↦ hspan (g * v j) (R.mul_mem hg (hv j))
  exact ⟨v, fun i j ↦ f j i, hspan, hf⟩

set_option maxHeartbeats 600000 in
private theorem global_local_charpoly {K E : Type*} [Field K] [CommRing E] [Algebra K E]
    {d : ℕ} [NeZero d] (R : Subalgebra K E) (π : E →ₐ[K] LaurentSeries K)
    (t g z : E) (hz : z ∈ R) (hz₀ : π z ≠ 0)
    (hzres : Function.Injective (fun i : Fin d ↦ ((π z).order * (i.val : ℤ)) % (d : ℤ)))
    (v : Fin d → E) (M : Matrix (Fin d) (Fin d) K[X])
    (hv : ∀ a ∈ R, ∃ f : Fin d → K[X], a = ∑ i, (Polynomial.aeval t (f i)) * v i)
    (hM : ∀ j, g * v j = ∑ i, (Polynomial.aeval t (M i j)) * v i)
    (u s : PowerSeries K) (hu : u.constantCoeff = 1) (hs : s = X ^ d * u)
    (hs₀ : s.constantCoeff = 0) (hs' : ell s ≠ 0) (hso : (ell s).order = (d : ℤ))
    (x : LaurentSeries K) (hx : localSubstHom hs₀ hs' x = π t)
    (A : Matrix (Fin d) (Fin d) (LaurentSeries K))
    (hA : ∀ j : Fin d, π g * lx K ^ j.val =
      ∑ i : Fin d, localSubstHom hs₀ hs' (A i j) * lx K ^ i.val) :
    A.charpoly = M.charpoly.map (Polynomial.aeval x).toRingHom ∧
      Polynomial.eval₂ (localSubstHom hs₀ hs') (π g) A.charpoly = 0 := by
  classical
  let L := LaurentSeries K
  let φ := localSubstHom hs₀ hs'
  letI : Algebra L L := φ.toAlgebra
  letI : Module L L := Algebra.toModule
  letI : SMul L L := φ.toAlgebra.toSMul
  obtain ⟨b, hb⟩ := local_power_basis d u s hu hs hs₀ hs' hso
  letI : Module.Finite L L := Module.Finite.of_basis b
  let w (i : Fin d) := π (v i)
  let Z (i : Fin d) := (π z) ^ i.val
  have hZ : LinearIndependent L Z := by
    apply laurent_residue_independent φ (d : ℤ) (fun a ↦ by rw [localSubstHom_order, hso])
    · exact fun i ↦ pow_ne_zero _ hz₀
    · intro i j hij
      apply hzres
      simpa only [Z, HahnSeries.order_pow, nsmul_eq_mul, mul_comm] using hij
  have hcard : Fintype.card (Fin d) = Module.finrank L L := (Module.finrank_eq_card_basis b).symm
  have hspanZ := hZ.span_eq_top_of_card_eq_finrank hcard
  have hπ (P : K[X]) : π (Polynomial.aeval t P) = φ (Polynomial.aeval x P) := by
    rw [aeval_localSubst, hx, Polynomial.aeval_algHom_apply]
  have hspan : ⊤ ≤ Submodule.span L (Set.range w) := by
    rw [← hspanZ]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨f, hf⟩ := hv (z ^ i.val) (R.pow_mem hz _)
    have he := congrArg π hf
    simp only [map_pow, map_mul, map_sum, hπ] at he
    change Z i = ∑ j, (Polynomial.aeval x (f j)) • w j at he
    rw [he]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, rfl⟩)
  let bw := basisOfTopLeSpanOfCardEqFinrank w hspan hcard
  have hbw : ∀ i, bw i = w i := fun i ↦ congrFun (coe_basisOfTopLeSpanOfCardEqFinrank w hspan hcard) i
  have hm : ∀ j, π g * w j =
      ∑ i, φ ((M.map (Polynomial.aeval x).toRingHom) i j) * w i := by
    intro j
    have he := congrArg π (hM j)
    simpa only [w, map_mul, map_sum, hπ, Matrix.map_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using he
  have hA' := multiplication_matrix_charpoly φ A (fun i ↦ lx K ^ i.val)
    (fun i ↦ lx K ^ i.val) (π g) hA b hb b hb
  have hM' := multiplication_matrix_charpoly φ (M.map (Polynomial.aeval x).toRingHom)
    w (fun i ↦ lx K ^ i.val) (π g) hm b hb bw hbw
  refine ⟨?_, ?_⟩
  · rw [hA', ← hM', Matrix.charpoly_map]
  · rw [hA', LinearMap.charpoly_toMatrix]
    exact Algebra.aeval_self_charpoly_lmul (π g)

private theorem local_matrix_exists {K : Type*} [Field K] {d : ℕ} [NeZero d]
    (u s : PowerSeries K) (hu : u.constantCoeff = 1) (hs : s = X ^ d * u)
    (hs₀ : s.constantCoeff = 0) (hs' : ell s ≠ 0) (hso : (ell s).order = (d : ℤ))
    (g : LaurentSeries K) :
    ∃ A : Matrix (Fin d) (Fin d) (LaurentSeries K), ∀ j : Fin d,
      g * lx K ^ j.val = ∑ i : Fin d, localSubstHom hs₀ hs' (A i j) * lx K ^ i.val := by
  let L := LaurentSeries K
  let φ := localSubstHom hs₀ hs'
  letI : Algebra L L := φ.toAlgebra
  letI : Module L L := Algebra.toModule
  letI : SMul L L := φ.toAlgebra.toSMul
  obtain ⟨b, hb⟩ := local_power_basis d u s hu hs hs₀ hs' hso
  refine ⟨fun i j ↦ b.repr (g * lx K ^ j.val) i, ?_⟩
  intro j
  have hsm (a v : L) : a • v = φ a * v := rfl
  simpa only [hb, hsm] using (b.sum_repr (g * lx K ^ j.val)).symm
end

section
open PowerSeries HahnSeries
open scoped BigOperators Polynomial

private theorem lx_pow_single (K : Type*) [Field K] (n : ℕ) :
    lx K ^ n = HahnSeries.single (n : ℤ) 1 := by
  simp [lx, HahnSeries.single_pow]

private theorem lx_zpow_single (K : Type*) [Field K] (n : ℤ) :
    lx K ^ n = HahnSeries.single n 1 := by
  cases n with
  | ofNat n => exact lx_pow_single K n
  | negSucc n =>
    rw [zpow_negSucc, lx_pow_single, HahnSeries.inv_single, inv_one]
    rfl

private theorem lc_pow {K : Type*} [Field K] (x : LaurentSeries K) (n : ℕ) :
    (x ^ n).leadingCoeff = x.leadingCoeff ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ x.leadingCoeff, HahnSeries.leadingCoeff_mul, ih]

private theorem lc_inv {K : Type*} [Field K] (x : LaurentSeries K) (hx : x ≠ 0) :
    x⁻¹.leadingCoeff = 1 / x.leadingCoeff := by
  apply (eq_div_iff (HahnSeries.leadingCoeff_ne_zero.mpr hx)).2
  rw [← HahnSeries.leadingCoeff_mul, inv_mul_cancel₀ hx, HahnSeries.leadingCoeff_one]

private theorem lc_zpow {K : Type*} [Field K] (x : LaurentSeries K) (hx : x ≠ 0) (n : ℤ) :
    (x ^ n).leadingCoeff = x.leadingCoeff ^ n := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using lc_pow x n
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, lc_inv _ (pow_ne_zero _ hx), lc_pow, one_div]

private theorem ell_coeff_zero {K : Type*} [Field K] (f : PowerSeries K) :
    (ell f).coeff 0 = f.constantCoeff := by
  simpa only [Nat.cast_zero, PowerSeries.coeff_zero_eq_constantCoeff] using
    LaurentSeries.coeff_coe_powerSeries f 0

set_option maxHeartbeats 650000 in
private theorem local_charpoly_regular_lead {K : Type*} [Field K] {d : ℕ} (hd : 0 < d)
    {t : PowerSeries K} (ht : t.constantCoeff = 0) (ht' : ell t ≠ 0) (hto : (ell t).order = (d : ℤ))
    (A : Matrix (Fin d) (Fin d) (LaurentSeries K)) (g : LaurentSeries K) (hg : g ≠ 0)
    (hgo : g.order = 0)
    (hA : ∀ j : Fin d, g * lx K ^ j.val = ∑ i : Fin d, localSubstHom ht ht' (A i j) * lx K ^ i.val) :
    (A.charpoly.coeff 0).coeff 0 = (-1 : K)^d * g.leadingCoeff^d := by
  classical
  let φ := localSubstHom ht ht'
  let w (i j : Fin d) := φ (A i j) * lx K ^ i.val
  have hq (i : Fin d) : lx K ^ i.val ≠ 0 := by
    rw [lx_pow_single]
    exact HahnSeries.single_ne_zero one_ne_zero
  have hφ (a : LaurentSeries K) : (φ a).order = (d : ℤ) * a.order := by
    rw [localSubstHom_order, hto]
  have hw (i j : Fin d) (h : w i j ≠ 0) :
      (w i j).order = (d : ℤ) * (A i j).order + i.val := by
    change (φ (A i j) * lx K ^ i.val).order = _
    rw [HahnSeries.order_mul (left_ne_zero_of_mul h) (hq i), hφ, lx_pow_single,
      HahnSeries.order_single one_ne_zero]
  have hmin (i j : Fin d) (h : A i j ≠ 0) : (j.val : ℤ) ≤ (w i j).order := by
    have hw₀ : w i j ≠ 0 :=
      mul_ne_zero ((φ.injective.ne h).trans_eq (map_zero φ)) (hq i)
    have hneq (i₁ i₂ : Fin d) (hne : i₁ ≠ i₂) (h₁ : w i₁ j ≠ 0) (h₂ : w i₂ j ≠ 0) :
        (w i₁ j).order ≠ (w i₂ j).order := by
      intro he
      have he' := congrArg (· % (d : ℤ)) he
      have h₁' : (i₁.val : ℤ) < d := by exact_mod_cast i₁.isLt
      have h₂' : (i₂.val : ℤ) < d := by exact_mod_cast i₂.isLt
      simp only [hw i₁ j h₁, hw i₂ j h₂, add_comm ((d : ℤ) * _),
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) h₁',
        Int.emod_eq_of_lt (Int.natCast_nonneg _) h₂'] at he'
      exact hne (Fin.ext (Int.ofNat.inj he'))
    have hm := order_sum_le_of_distinct (fun a ↦ w a j) hneq i hw₀
    change (∑ a, localSubstHom ht ht' (A a j) * lx K ^ a.val).order ≤ _ at hm
    rw [← hA, HahnSeries.order_mul hg (hq j), hgo, lx_pow_single,
      HahnSeries.order_single one_ne_zero, zero_add] at hm
    exact hm
  have hpos : ∀ i j, 0 ≤ (A i j).order := by
    intro i j
    by_cases h : A i j = 0
    · simp [h]
    have hd' : (0 : ℤ) < d := by exact_mod_cast hd
    have hi' : (i.val : ℤ) < d := by exact_mod_cast i.isLt
    have hh := hmin i j h
    rw [hw i j (mul_ne_zero ((φ.injective.ne h).trans_eq (map_zero φ)) (hq i))] at hh
    by_contra! hn
    have hm : (d : ℤ) * (A i j).order ≤ (d : ℤ) * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) hd'.le
    omega
  choose B hB using fun i j ↦ ell_exists_of_order_nonneg (A i j) (hpos i j)
  let P : Matrix (Fin d) (Fin d) (PowerSeries K) := Matrix.of B
  let N := P.map PowerSeries.constantCoeff
  have hP : P.map (HahnSeries.ofPowerSeries ℤ K) = A := by
    apply Matrix.ext
    exact hB
  have hN (i j : Fin d) : N i j = (φ (A i j)).coeff 0 := by
    change (B i j).constantCoeff = (localSubstHom ht ht' (A i j)).coeff 0
    rw [← hB, localSubstHom_ell, ell_coeff_zero, subst_const ht]
  have htri : N.IsLowerTriangular := by
    intro i j hij
    rw [hN]
    by_cases he : A i j = 0
    · simp [he, φ]
    apply HahnSeries.coeff_eq_zero_of_lt_order
    have hw₀ : w i j ≠ 0 :=
      mul_ne_zero ((φ.injective.ne he).trans_eq (map_zero φ)) (hq i)
    have hm' := hmin i j he
    rw [hw i j hw₀] at hm'
    rw [hφ]
    have hh : i.val < j.val := hij
    omega
  have hdiag (j : Fin d) : N j j = g.leadingCoeff := by
    have he := congrArg (fun f : LaurentSeries K ↦ f.coeff (j.val : ℤ)) (hA j)
    change (g * lx K ^ j.val).coeff (j.val : ℤ) = (∑ i, w i j).coeff (j.val : ℤ) at he
    rw [lx_pow_single, HahnSeries.coeff_mul_single, sub_self, mul_one,
      ← hgo, ← HahnSeries.leadingCoeff_eq] at he
    rw [show (∑ i, w i j).coeff (j.val : ℤ) = ∑ i, (w i j).coeff (j.val : ℤ) from
      map_sum (HahnSeries.coeff.addMonoidHom _) _ _, Finset.sum_eq_single j] at he
    · rw [hN]
      change _ = _
      rw [show (w j j).coeff (j.val : ℤ) = (φ (A j j)).coeff 0 by
        change (φ (A j j) * _).coeff _ = _
        rw [lx_pow_single, HahnSeries.coeff_mul_single, sub_self, mul_one]] at he
      exact he.symm
    · intro i _ hij
      by_cases hi : A i j = 0
      · simp [w, hi, φ]
      apply HahnSeries.coeff_eq_zero_of_lt_order
      refine lt_of_le_of_ne (hmin i j hi) ?_
      intro he'
      have hw₀ : w i j ≠ 0 :=
        mul_ne_zero ((φ.injective.ne hi).trans_eq (map_zero φ)) (hq i)
      rw [hw i j hw₀] at he'
      have hm := congrArg (· % (d : ℤ)) he'
      have hi' : (i.val : ℤ) < d := by exact_mod_cast i.isLt
      have hj' : (j.val : ℤ) < d := by exact_mod_cast j.isLt
      simp only [add_comm ((d : ℤ) * _), Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) hi', Int.emod_eq_of_lt (Int.natCast_nonneg _) hj'] at hm
      exact hij (Fin.ext (Int.ofNat.inj hm.symm))
    · simp
  have hdet : N.det = g.leadingCoeff ^ d := by
    rw [Matrix.det_of_isLowerTriangular N htri]
    simp [hdiag]
  have hchar : N.charpoly.coeff 0 = (-1 : K)^d * g.leadingCoeff^d := by
    have he := Matrix.det_eq_sign_charpoly_coeff N
    rw [hdet, Fintype.card_fin] at he
    calc
      _ = (-1 : K)^d * ((-1 : K)^d * N.charpoly.coeff 0) := by
        rw [← mul_assoc, ← mul_pow]; simp
      _ = _ := by rw [← he]
  rw [← hP, Matrix.charpoly_map, Polynomial.coeff_map]
  rw [ell_coeff_zero]
  rw [show N.charpoly = P.charpoly.map PowerSeries.constantCoeff from Matrix.charpoly_map _ _,
    Polynomial.coeff_map] at hchar
  exact hchar

private theorem local_charpoly_lead_at_multiple {K : Type*} [Field K] {d : ℕ} (hd : 0 < d)
    {t : PowerSeries K} (ht : t.constantCoeff = 0) (ht' : ell t ≠ 0)
    (hto : (ell t).order = (d : ℤ)) (htc : (ell t).leadingCoeff = 1)
    (A : Matrix (Fin d) (Fin d) (LaurentSeries K)) (g : LaurentSeries K) (hg : g ≠ 0)
    (m : ℤ) (hgo : g.order = (d : ℤ) * m)
    (hA : ∀ j : Fin d, g * lx K ^ j.val = ∑ i : Fin d, localSubstHom ht ht' (A i j) * lx K ^ i.val) :
    (A.charpoly.coeff 0).coeff ((d : ℤ) * m) = (-1 : K)^d * g.leadingCoeff^d := by
  classical
  let φ := localSubstHom ht ht'
  let a := lx K ^ (-m)
  have ha : φ a = ell t ^ (-m) := by dsimp only [a, φ]; rw [map_zpow₀, localSubstHom_lx]
  have ha₀ : φ a ≠ 0 := by rw [ha]; exact zpow_ne_zero _ ht'
  let G := φ a * g
  let B : Matrix (Fin d) (Fin d) (LaurentSeries K) := a • A
  have hG : G.order = 0 := by
    dsimp only [G]
    rw [HahnSeries.order_mul ha₀ hg, ha, laurent_order_zpow ht', hto, hgo]
    ring
  have hGc : G.leadingCoeff = g.leadingCoeff := by
    dsimp only [G]
    rw [HahnSeries.leadingCoeff_mul, ha, lc_zpow _ ht', htc, one_zpow, one_mul]
  have hB : ∀ j : Fin d, G * lx K ^ j.val =
      ∑ i : Fin d, φ (B i j) * lx K ^ i.val := by
    intro j
    simp only [G, B, mul_assoc, hA, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, map_mul]
    rfl
  have hh := local_charpoly_regular_lead hd ht ht' hto B G (mul_ne_zero ha₀ hg) hG hB
  rw [hGc] at hh
  have hm := charpoly_coeff_smul A a d (by simp)
  simp only [Fintype.card_fin, Nat.sub_self] at hm
  change B.charpoly.coeff 0 = _ at hm
  rw [hm] at hh
  dsimp only [a] at hh
  have he : (lx K ^ (-m)) ^ d = lx K ^ ((d : ℤ) * -m) := by
    rw [mul_comm, zpow_mul, zpow_natCast]
  rw [he, lx_zpow_single, HahnSeries.coeff_single_mul] at hh
  simpa only [one_mul, zero_sub, mul_neg, neg_neg] using hh

private theorem coeff_aeval_single {K : Type*} [Field K] (s : ℤ) (hs : s ≠ 0) (a : K)
    (P : K[X]) (n : ℕ) :
    (Polynomial.aeval (HahnSeries.single s a : LaurentSeries K) P).coeff ((n : ℤ) * s) =
      P.coeff n * a ^ n := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [map_add, HahnSeries.coeff_add, hP, hQ, Polynomial.coeff_add, add_mul]
  | monomial m b =>
    rw [Polynomial.aeval_monomial, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      HahnSeries.single_pow, HahnSeries.single_mul_single, zero_add, nsmul_eq_mul,
      Polynomial.coeff_monomial]
    by_cases h : m = n
    · subst m
      simp
    · have h' : (n : ℤ) * s ≠ (m : ℤ) * s := fun he ↦ h (Int.ofNat.inj (mul_right_cancel₀ hs he).symm)
      rw [HahnSeries.coeff_single_of_ne h', if_neg h, zero_mul]
end

section
open OMA.S_mo_124243 UpperHalfPlane
open PowerSeries HahnSeries ModularGroup Matrix.SpecialLinearGroup
open scoped Polynomial BigOperators MatrixGroups ModularForm

private theorem map_const_coeff {K : Type*} [Semiring K] (r : ℤ →+* K) (F : PowerSeries ℤ) :
    (F.map r).constantCoeff = r F.constantCoeff := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff]

set_option maxHeartbeats 800000 in
private theorem pol_eval_lx {K : Type*} [Field K] (P : K[X]) :
    Polynomial.aeval (lx K) P = ell (P : PowerSeries K) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    change _ = (HahnSeries.ofPowerSeries ℤ K) (Polynomial.coeToPowerSeries.ringHom (P + Q))
    rw [map_add, map_add, map_add, hP, hQ]
    rfl
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C]
    change _ = (HahnSeries.ofPowerSeries ℤ K)
      (Polynomial.coeToPowerSeries.ringHom (Polynomial.C a * Polynomial.X ^ n))
    rw [map_mul, map_pow, map_mul, map_pow]
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, Polynomial.coe_X, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X,
      LaurentSeries.algebraMap_apply]

private theorem localSubstHom_single_neg {K : Type*} [Field K] {s : PowerSeries K}
    (hs₀ : s.constantCoeff = 0) (hs' : ell s ≠ 0) (c : K) :
    localSubstHom hs₀ hs' (HahnSeries.single (-1 : ℤ) c) =
      algebraMap K (LaurentSeries K) c / ell s := by
  have he : HahnSeries.single (-1 : ℤ) c =
      algebraMap K (LaurentSeries K) c * (lx K)⁻¹ := by
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, lx, HahnSeries.inv_single,
      inv_one, HahnSeries.single_mul_single, zero_add, mul_one]
  rw [he, map_mul, map_inv₀, localSubstHom_scalar, localSubstHom_lx, div_eq_mul_inv]

private theorem residue_neg_one (d : ℕ) (a c : ℤ) (ha : a = (d : ℤ) * c - 1) :
    Function.Injective (fun i : Fin d ↦ (a * (i.val : ℤ)) % (d : ℤ)) := by
  intro i j h
  have hi : (i.val : ℤ) < d := by exact_mod_cast i.isLt
  have hj : (j.val : ℤ) < d := by exact_mod_cast j.isLt
  have he (v : Fin d) : a * (v.val : ℤ) = -(v.val : ℤ) + (d : ℤ) * (c * v.val) := by
    rw [ha]
    ring
  change a * (i.val : ℤ) % (d : ℤ) = a * (j.val : ℤ) % (d : ℤ) at h
  rw [he i, he j, Int.add_mul_emod_self_left, Int.add_mul_emod_self_left] at h
  have hi₀ : 0 ≤ (i.val : ℤ) := Int.natCast_nonneg _
  have hj₀ : 0 ≤ (j.val : ℤ) := Int.natCast_nonneg _
  have h' : (i.val : ℤ) % (d : ℤ) = (j.val : ℤ) % (d : ℤ) := by
    have h'' : -(i.val : ℤ) ≡ -(j.val : ℤ) [ZMOD (d : ℤ)] := h
    simpa only [neg_neg] using (h''.neg : -( -(i.val : ℤ)) ≡ -( -(j.val : ℤ)) [ZMOD (d : ℤ)]).eq
  rw [Int.emod_eq_of_lt hi₀ hi, Int.emod_eq_of_lt hj₀ hj] at h'
  exact Fin.ext (Int.ofNat.inj h')

set_option maxHeartbeats 800000 in
private theorem cusp_basis_witness (p : ℕ) (hp : 0 < p) (hp₁ : 1 < p) :
    ∃ z ∈ cuspRegularAlgebra p hp, z.1 ≠ 0 ∧ z.2 ≠ 0 ∧
      z.1.order = ((p - 1 : ℕ) : ℤ) - 1 ∧
      z.2.order = -((p - 1 : ℕ) : ℤ) - p := by
  let f₀ : ModularForm 𝒮ℒ 12 := ModularForm.E (show 3 ≤ (12 : ℕ) by decide)
  let f : ModularForm (Level p) (12 * ((1 : ℕ) : ℤ)) :=
    (restrictLevel (show Level p ≤ 𝒮ℒ by
      rintro _ ⟨γ, _, rfl⟩; exact ⟨γ, rfl⟩) f₀).mcast (by norm_num)
  let D := ell cuspComplexDelta
  let E := ell (PowerSeries.expand p hp.ne' cuspComplexDelta)
  have hD := cuspDelta_specs p hp
  have hD₀ : D ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp (hD.2.1.trans_ne one_ne_zero)
  have hE₀ : E ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp (hD.2.2.2.trans_ne one_ne_zero)
  let e := qExpansion 1 f₀
  have he : e.constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    exact EisensteinSeries.E_qExpansion_coeff_zero (by decide : 3 ≤ (12 : ℕ)) (by decide)
  have he' : (PowerSeries.expand p hp.ne' e).constantCoeff = 1 := by
    rwa [PowerSeries.constantCoeff_expand]
  have hfo : (cuspQuotient f).1.order = -1 ∧ (cuspQuotient f).2.order = -(p : ℤ) ∧
      (cuspQuotient f).1 ≠ 0 ∧ (cuspQuotient f).2 ≠ 0 := by
    rw [cuspQuotient, levelOne_cuspPair hp f (f₀.mcast (by norm_num)) rfl, cuspD_pair p hp, pow_one]
    change (ell e / D).order = _ ∧ (ell (PowerSeries.expand p hp.ne' e) / E).order = _ ∧ _ ∧ _
    have e₁ := ell_constant e (he.trans_ne one_ne_zero)
    have e₂ := ell_constant _ (he'.trans_ne one_ne_zero)
    have he₁ : ell e ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp (e₁.2.trans_ne (he.trans_ne one_ne_zero))
    have he₂ : ell (PowerSeries.expand p hp.ne' e) ≠ 0 :=
      HahnSeries.leadingCoeff_ne_zero.mp (e₂.2.trans_ne (he'.trans_ne one_ne_zero))
    refine ⟨?_, ?_, div_ne_zero he₁ hD₀, div_ne_zero he₂ hE₀⟩
    · rw [div_eq_mul_inv, HahnSeries.order_mul he₁ (inv_ne_zero hD₀), laurent_order_inv hD₀,
        e₁.1, hD.1, zero_add]
    · rw [div_eq_mul_inv, HahnSeries.order_mul he₂ (inv_ne_zero hE₀), laurent_order_inv hE₀,
        e₂.1, hD.2.2.1, zero_add]
  let T := cuspCoordinate p hp
  have heT₁ : T.1 = E / D := congrArg Prod.fst (cuspCoordinate_pair p hp)
  let c := (p : ℂ) ^ (-(12 : ℤ))
  have hc : c ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hp.ne')
  have hca : algebraMap ℂ CSeries c ≠ 0 :=
    ((algebraMap ℂ CSeries).injective.ne hc).trans_eq (map_zero _)
  have heT₂ : T.2 = algebraMap ℂ CSeries c / T.1 := cuspCoordinate_second p hp
  have hT₁ : T.1 ≠ 0 := by rw [heT₁]; exact div_ne_zero hE₀ hD₀
  have hT₂ : T.2 ≠ 0 := by rw [heT₂]; exact div_ne_zero hca hT₁
  have hTo₁ : T.1.order = ((p - 1 : ℕ) : ℤ) := by
    rw [heT₁, div_eq_mul_inv, HahnSeries.order_mul hE₀ (inv_ne_zero hD₀), laurent_order_inv hD₀,
      hD.1, hD.2.2.1, Nat.cast_sub hp₁.le]
    ring
  have hTo₂ : T.2.order = -((p - 1 : ℕ) : ℤ) := by
    rw [heT₂, div_eq_mul_inv, HahnSeries.order_mul hca
      (inv_ne_zero hT₁), laurent_order_inv hT₁, hTo₁, LaurentSeries.algebraMap_apply,
      HahnSeries.C_apply, HahnSeries.order_single hc, zero_add]
  let z := T * cuspQuotient f
  have hz₁ : z.1.order = ((p - 1 : ℕ) : ℤ) - 1 := by
    change (T.1 * (cuspQuotient f).1).order = _
    rw [HahnSeries.order_mul hT₁ hfo.2.2.1, hTo₁, hfo.1, sub_eq_add_neg]
  refine ⟨z, mem_cuspRegular ((cuspQuotientAlgebra p hp).mul_mem (cuspCoordinate_mem p hp)
    ⟨1, f, rfl⟩) (by rw [hz₁]; omega), mul_ne_zero hT₁ hfo.2.2.1,
    mul_ne_zero hT₂ hfo.2.2.2, hz₁, ?_⟩
  change (T.2 * (cuspQuotient f).2).order = _
  rw [HahnSeries.order_mul hT₂ hfo.2.2.2, hTo₂, hfo.2.1, sub_eq_add_neg]

private theorem cusp_pair_ne_zero {p : ℕ} (hp : 0 < p) {w : ℤ}
    (f : ModularForm (Level p) w) (hf : f ≠ 0) :
    (cuspExpansionPair f).1 ≠ 0 ∧ (cuspExpansionPair f).2 ≠ 0 := by
  have hs : cuspS f ≠ 0 := by
    intro he
    apply hf
    apply DFunLike.coe_injective
    funext z
    let w : ℍ := S⁻¹ • z
    have h := congrFun (coe_cuspS (f := f)) w
    rw [he, ModularForm.SL_slash_apply, ModularGroup.denom_S] at h
    change 0 = f (S • (S⁻¹ • z)) * (w : ℂ) ^ _ at h
    rw [smul_inv_smul] at h
    exact (mul_eq_zero.mp h.symm).resolve_right (zpow_ne_zero _ (UpperHalfPlane.ne_zero w))
  constructor
  · intro h
    apply hf
    apply (ModularForm.qExpansion_eq_zero_iff one_pos (gamma0_period p) f).mp
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_zero]
    exact h
  · intro h
    apply hs
    apply (ModularForm.qExpansion_eq_zero_iff (Nat.cast_pos.mpr hp) (other_period p) (cuspS f)).mp
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_zero]
    exact h

private theorem cusp_shift_orders (p : ℕ) (hp : 0 < p) (hp₁ : 1 < p) {k : ℕ}
    (f : ModularForm (Level p) (12 * (k : ℤ))) (hf : f ≠ 0) :
    let d := p - 1
    let t := cuspCoordinate p hp
    let H := t ^ k * cuspQuotient f
    H.1 ≠ 0 ∧ H.2 ≠ 0 ∧
      (d : ℤ) * k - k ≤ H.1.order ∧ -((d : ℤ) * k) - (p : ℤ) * k ≤ H.2.order := by
  intro d t H
  have hD := cuspDelta_specs p hp
  let D := ell cuspComplexDelta
  let E := ell (PowerSeries.expand p hp.ne' cuspComplexDelta)
  have hD₀ : D ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp (hD.2.1.trans_ne one_ne_zero)
  have hE₀ : E ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp (hD.2.2.2.trans_ne one_ne_zero)
  have hF := cusp_pair_ne_zero hp f hf
  have hC : (p : ℂ)^(-(12 : ℤ)) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hp.ne')
  let C := algebraMap ℂ CSeries ((p : ℂ)^(-(12 : ℤ)))
  have hC₀ : C ≠ 0 := ((algebraMap ℂ CSeries).injective.ne hC).trans_eq (map_zero _)
  have hCorder : C.order = 0 := by
    dsimp only [C]
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.order_single hC]
  rw [show H = (E / D, C * D / E) ^ k *
      (cuspExpansionPair f / (D, E) ^ k) by
        dsimp only [H, t]; rw [cuspCoordinate_pair, cuspQuotient, cuspD_pair p hp]]
  have hT₁ := div_ne_zero hE₀ hD₀
  have hT₂ := div_ne_zero (mul_ne_zero hC₀ hD₀) hE₀
  have hQ₁ := div_ne_zero hF.1 (pow_ne_zero k hD₀)
  have hQ₂ := div_ne_zero hF.2 (pow_ne_zero k hE₀)
  change (E / D)^k * ((cuspExpansionPair f).1 / D^k) ≠ 0 ∧
    (C * D / E)^k * ((cuspExpansionPair f).2 / E^k) ≠ 0 ∧ _ ∧ _
  refine ⟨mul_ne_zero (pow_ne_zero _ hT₁) hQ₁, mul_ne_zero (pow_ne_zero _ hT₂) hQ₂, ?_, ?_⟩
  · change _ ≤ ((E / D)^k * ((cuspExpansionPair f).1 / D^k)).order
    rw [HahnSeries.order_mul (pow_ne_zero _ hT₁) hQ₁, HahnSeries.order_pow,
      div_eq_mul_inv, HahnSeries.order_mul hE₀ (inv_ne_zero hD₀), laurent_order_inv hD₀,
      div_eq_mul_inv, HahnSeries.order_mul hF.1 (inv_ne_zero (pow_ne_zero _ hD₀)),
      laurent_order_inv (pow_ne_zero _ hD₀), HahnSeries.order_pow, hD.1, hD.2.2.1]
    have hh := ell_order_nonneg (qExpansion 1 f)
    dsimp only [d]
    simp only [nsmul_eq_mul, Nat.cast_sub hp₁.le, Nat.cast_one]
    change 0 ≤ (cuspExpansionPair f).1.order at hh
    nlinarith
  · change _ ≤ ((C * D / E)^k * ((cuspExpansionPair f).2 / E^k)).order
    rw [HahnSeries.order_mul (pow_ne_zero _ hT₂) hQ₂, HahnSeries.order_pow,
      div_eq_mul_inv, HahnSeries.order_mul (mul_ne_zero hC₀ hD₀) (inv_ne_zero hE₀),
      HahnSeries.order_mul hC₀ hD₀, laurent_order_inv hE₀, div_eq_mul_inv,
      HahnSeries.order_mul hF.2 (inv_ne_zero (pow_ne_zero _ hE₀)),
      laurent_order_inv (pow_ne_zero _ hE₀), HahnSeries.order_pow, hCorder, hD.1, hD.2.2.1]
    have hh := ell_order_nonneg (qExpansion (p : ℝ) (cuspS f))
    dsimp only [d]
    simp only [nsmul_eq_mul, Nat.cast_sub hp₁.le, Nat.cast_one]
    change 0 ≤ (cuspExpansionPair f).2.order at hh
    nlinarith
end

section
open OMA.S_mo_124243 UpperHalfPlane
open PowerSeries HahnSeries
open scoped Polynomial BigOperators MatrixGroups ModularForm

private theorem polynomial_aeval_int (x : CSeries) (Q : ℤ[X]) :
    Polynomial.aeval x (Q.map (Int.castRingHom ℂ)) =
      Polynomial.eval₂ (Int.castRingHom CSeries) x Q := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

private theorem charpoly_equation_sum {K : Type*} [Field K] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) (LaurentSeries K)) (φ : LaurentSeries K →+* LaurentSeries K)
    (z : LaurentSeries K) (h : Polynomial.eval₂ φ z A.charpoly = 0) :
    z^d + ∑ i ∈ Finset.range d, φ (A.charpoly.coeff i) * z^i = 0 := by
  have hd : A.charpoly.natDegree = d := by simp
  have hmon := A.charpoly_monic
  have hn : A.charpoly.natDegree < d + 1 := by omega
  have hc := hmon.coeff_natDegree
  rw [hd] at hc
  rw [Polynomial.eval₂_eq_sum_range' φ hn, Finset.sum_range_succ,
    hc, map_one, one_mul, add_comm] at h
  exact h

set_option maxHeartbeats 1200000 in
private theorem cusp_charpoly (p : ℕ) (hp : p.Prime) (k : ℕ)
    (f : ModularForm (Level p) (12 * (k : ℤ))) (hf : f ≠ 0)
    (F : PowerSeries ℤ) (hF : complexSeries F = qExpansion 1 f) :
    let d := p - 1
    let t := cuspCoordinate p hp.pos
    let H := t ^ k * cuspQuotient f
    let c := (p : ℂ) ^ (-(12 : ℤ))
    ∃ Q : ℕ → ℤ[X],
      (H.1 ^ d + ∑ i ∈ Finset.range d,
        Polynomial.eval₂ (Int.castRingHom CSeries) t.1 (Q i) * H.1 ^ i = 0) ∧
      (∀ i < d, ∀ n, (Q i).coeff n ≠ 0 →
        let a := k * (d-i)
        d * a ≤ d * n + a ∧ d * n ≤ d * (2*a) + a) ∧
      (∀ L R : ℤ, H.1.order = (d : ℤ) * L → H.2.order = (d : ℤ) * R →
        ∀ n₁ n₂ : ℕ, (n₁ : ℤ) = (d : ℤ) * L → -(n₂ : ℤ) = (d : ℤ) * R →
        ((Q 0).coeff n₁ : ℂ) = (-1)^d * H.1.leadingCoeff^d ∧
        ((Q 0).coeff n₂ : ℂ) * c^n₂ = (-1)^d * H.2.leadingCoeff^d) := by
  classical
  intro d t H c
  have hp₁ := hp.one_lt
  have hd : 0 < d := by dsimp [d]; omega
  have hpd : (p : ℤ) = (d : ℤ) + 1 := by
    dsimp [d]; rw [Nat.cast_sub hp₁.le, Nat.cast_one]; omega
  letI : NeZero d := ⟨hd.ne'⟩
  letI : Fact p.Prime := ⟨hp⟩
  let K := CSeries
  let R := cuspRegularAlgebra p hp.pos
  let u₀ := coordinateUnit p hp.ne_zero
  let u := complexSeries u₀
  let s : PowerSeries ℂ := X ^ d * u
  have hu₀ : u₀.constantCoeff = 1 := coordinateUnit_const p hp.ne_zero
  have hu : u.constantCoeff = 1 := by rw [show u = complexSeries u₀ from rfl, map_const_coeff, hu₀, map_one]
  have hs₀ : s.constantCoeff = 0 := by
    change PowerSeries.constantCoeff (X ^ d * u) = 0
    simp [hd.ne']
  obtain ⟨hs', hso, hsl⟩ := ell_monomial_unit d u hu
  have ht : t.1 = ell s := by
    dsimp only [t]
    rw [cuspCoordinate_first p hp.pos hp₁.le]
    simp only [s, u, complexSeries, map_mul, map_pow, PowerSeries.map_X]
    rfl
  have ht₂ : t.2 = algebraMap ℂ K c / ell s := (cuspCoordinate_second p hp.pos).trans (by rw [ht])
  have hc : c ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hc' : algebraMap ℂ K c ≠ 0 := by
    exact ((algebraMap ℂ K).injective.ne hc).trans_eq (map_zero _)
  have ht₂₀ : t.2 ≠ 0 := by rw [ht₂]; exact div_ne_zero hc' hs'
  have ht₂o : t.2.order = -(d : ℤ) := by
    rw [ht₂, div_eq_mul_inv, HahnSeries.order_mul hc' (inv_ne_zero hs'),
      laurent_order_inv hs', hso, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      HahnSeries.order_single hc, zero_add]
  obtain ⟨H₀, hH₀⟩ := cuspShift_first p hp.pos hp₁ k f F hF
  have htMem : t ∈ R := mem_cuspRegular (cuspCoordinate_mem p hp.pos) (by rw [ht, hso]; positivity)
  have hHMem : H ∈ R := mem_cuspRegular
    ((cuspQuotientAlgebra p hp.pos).mul_mem
      ((cuspQuotientAlgebra p hp.pos).pow_mem (cuspCoordinate_mem p hp.pos) k) ⟨k, f, rfl⟩)
    (by change 0 ≤ H.1.order; rw [hH₀]; apply ell_order_nonneg)
  obtain ⟨z, hz, hz₁, hz₂, hzo₁, hzo₂⟩ := cusp_basis_witness p hp.pos hp₁
  obtain ⟨v, M, hv, hM⟩ := exists_global_matrix hd R t H htMem hHMem ht₂₀ ht₂o
    (cuspRegular_constant p hp.pos)
  let φ := localSubstHom hs₀ hs'
  let x₁ := lx ℂ
  let x₂ : CSeries := HahnSeries.single (-1 : ℤ) c
  have hx₁ : φ x₁ = t.1 := (localSubstHom_lx hs₀ hs').trans ht.symm
  have hx₂ : φ x₂ = t.2 := (localSubstHom_single_neg hs₀ hs' c).trans ht₂.symm
  have hsmap : s = complexSeries (X ^ d * u₀) := by
    simp only [s, u, complexSeries, map_mul, map_pow, PowerSeries.map_X]
  obtain ⟨B, hB⟩ := integral_local_matrix d H₀ u₀ hu₀ s hsmap hs₀ hs'
  let castSeries := (HahnSeries.ofPowerSeries ℤ ℂ).comp (PowerSeries.map (Int.castRingHom ℂ))
  let A₁ := B.map castSeries
  have hA₁ : ∀ j : Fin d, H.1 * lx ℂ ^ j.val = ∑ i : Fin d, φ (A₁ i j) * lx ℂ ^ i.val := by
    intro j
    rw [show H.1 = ell (complexSeries H₀) from hH₀]
    exact hB j
  obtain ⟨A₂, hA₂⟩ := local_matrix_exists u s hu rfl hs₀ hs' hso H.2
  have hr₁ := residue_neg_one d z.1.order 1 (by rw [hzo₁, mul_one])
  have hr₂ := residue_neg_one d z.2.order (-2) (by rw [hzo₂, hpd]; ring)
  obtain ⟨hP₁, he₁⟩ := global_local_charpoly R (AlgHom.fst ℂ K K) t H z hz hz₁ hr₁ v M hv hM
    u s hu rfl hs₀ hs' hso x₁ hx₁ A₁ hA₁
  obtain ⟨hP₂, _⟩ := global_local_charpoly R (AlgHom.snd ℂ K K) t H z hz hz₂ hr₂ v M hv hM
    u s hu rfl hs₀ hs' hso x₂ hx₂ A₂ hA₂
  have hQ₀ (i : ℕ) : ∃ Q : ℤ[X], Q.map (Int.castRingHom ℂ) = M.charpoly.coeff i := by
    apply polynomial_of_integer_series _ (B.charpoly.coeff i)
    have e := congrArg (fun P : CSeries[X] ↦ P.coeff i) hP₁
    change (B.map castSeries).charpoly.coeff i = (M.charpoly.map (Polynomial.aeval x₁).toRingHom).coeff i at e
    rw [Matrix.charpoly_map, Polynomial.coeff_map, Polynomial.coeff_map] at e
    exact ((pol_eval_lx (M.charpoly.coeff i)).symm.trans e.symm)
  choose Q hQ using hQ₀
  have hCoe₁ (i : ℕ) : A₁.charpoly.coeff i =
      Polynomial.aeval x₁ ((Q i).map (Int.castRingHom ℂ)) := by
    rw [hP₁, Polynomial.coeff_map, hQ]; rfl
  have hCoe₂ (i : ℕ) : A₂.charpoly.coeff i =
      Polynomial.aeval x₂ ((Q i).map (Int.castRingHom ℂ)) := by
    rw [hP₂, Polynomial.coeff_map, hQ]; rfl
  have hφ (a : CSeries) : (φ a).order = (d : ℤ) * a.order := by
    rw [show φ = localSubstHom hs₀ hs' from rfl, localSubstHom_order, hso]
  obtain ⟨hH₁, hH₂, hHo₁, hHo₂⟩ := cusp_shift_orders p hp.pos hp₁ f hf
  refine ⟨Q, ?_, ?_, ?_⟩
  · have h := charpoly_equation_sum A₁ φ H.1 he₁
    simp_rw [hCoe₁, show φ = localSubstHom hs₀ hs' from rfl, aeval_localSubst,
      ← show φ = localSubstHom hs₀ hs' from rfl, hx₁, polynomial_aeval_int] at h
    exact h
  · intro i hi n hn a
    have h₁ : (A₁.charpoly.coeff i).coeff n = ((Q i).coeff n : ℂ) := by
      rw [hCoe₁, show x₁ = HahnSeries.single (1 : ℤ) (1 : ℂ) from rfl]
      simpa only [mul_one, one_pow, Polynomial.coeff_map, Int.coe_castRingHom] using
        coeff_aeval_single (1 : ℤ) one_ne_zero (1 : ℂ) ((Q i).map (Int.castRingHom ℂ)) n
    have h₂ : (A₂.charpoly.coeff i).coeff (-(n : ℤ)) = ((Q i).coeff n : ℂ) * c^n := by
      rw [hCoe₂]
      simpa only [x₂, mul_neg, mul_one, Polynomial.coeff_map, Int.coe_castRingHom] using
        coeff_aeval_single (-1 : ℤ) (by decide) c ((Q i).map (Int.castRingHom ℂ)) n
    have hn' : ((Q i).coeff n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hn₁ := h₁.trans_ne hn'
    have hn₂ := h₂.trans_ne (mul_ne_zero hn' (pow_ne_zero _ hc))
    have hb₁ := HahnSeries.order_le_of_coeff_ne_zero hn₁
    have hb₂ := HahnSeries.order_le_of_coeff_ne_zero hn₂
    have hsub : d - (d - i) = i := by omega
    have bound₁ := local_charpoly_order φ hφ A₁ H.1 hH₁ hA₁ (d-i) (Nat.sub_le ..)
      (by rw [hsub]; exact fun e ↦ hn₁ (by simp [e]))
    have bound₂ := local_charpoly_order φ hφ A₂ H.2 hH₂ hA₂ (d-i) (Nat.sub_le ..)
      (by rw [hsub]; exact fun e ↦ hn₂ (by simp [e]))
    rw [hsub] at bound₁ bound₂
    have hd' : (0 : ℤ) ≤ d := by positivity
    have hj' : (0 : ℤ) ≤ ((d-i : ℕ) : ℤ) := by positivity
    have b₁ := mul_le_mul_of_nonneg_left hHo₁ hj'
    have b₂ := mul_le_mul_of_nonneg_left hHo₂ hj'
    have s₁ := mul_le_mul_of_nonneg_left hb₁ hd'
    have s₂ := mul_le_mul_of_nonneg_left hb₂ hd'
    change (d : ℤ) * k - k ≤ H.1.order at hHo₁
    change -((d : ℤ) * k) - (p : ℤ)*k ≤ H.2.order at hHo₂
    change ((d-i : ℕ) : ℤ) * ((d : ℤ)*k-k) ≤ _ at b₁
    change ((d-i : ℕ) : ℤ) * (-((d : ℤ)*k)-(p : ℤ)*k) ≤ _ at b₂
    rw [hpd] at b₂
    constructor
    · have he : (d : ℤ) * (a : ℤ) ≤ (d : ℤ) * n + a := by
        simp only [a, Nat.cast_mul]
        linarith only [b₁, bound₁, s₁]
      exact_mod_cast he
    · have he : (d : ℤ) * n ≤ (d : ℤ) * (2*a) + a := by
        simp only [a, Nat.cast_mul]
        linarith only [b₂, bound₂, s₂]
      exact_mod_cast he
  · intro L R' hL hR n₁ n₂ hn₁ hn₂
    have hh₁ := local_charpoly_lead_at_multiple hd hs₀ hs' hso hsl A₁ H.1 hH₁ L hL hA₁
    have hh₂ := local_charpoly_lead_at_multiple hd hs₀ hs' hso hsl A₂ H.2 hH₂ R' hR hA₂
    have bb₁ := coeff_aeval_single (1 : ℤ) one_ne_zero (1 : ℂ) ((Q 0).map (Int.castRingHom ℂ)) n₁
    have bb₂ := coeff_aeval_single (-1 : ℤ) (by decide) c ((Q 0).map (Int.castRingHom ℂ)) n₂
    simp only [mul_one, one_pow, Polynomial.coeff_map, Int.coe_castRingHom, hn₁] at bb₁
    simp only [mul_neg, mul_one, Polynomial.coeff_map, Int.coe_castRingHom, hn₂] at bb₂
    -- The leading exponent of the local characteristic constant is the order of H.
    rw [hCoe₁] at hh₁
    rw [hCoe₂] at hh₂
    exact ⟨bb₁.symm.trans hh₁, bb₂.symm.trans hh₂⟩
end

section
open OMA.S_mo_124243 UpperHalfPlane
open PowerSeries HahnSeries
open scoped Polynomial BigOperators MatrixGroups ModularForm

private theorem cusp_shift_level_one (p : ℕ) (hp : p.Prime) {k : ℕ}
    (f : ModularForm (Level p) (12 * (k : ℤ))) (F : PowerSeries ℤ)
    (hF : complexSeries F = qExpansion 1 f) (ha : F.constantCoeff ≠ 0)
    (f₀ : ModularForm 𝒮ℒ (12 * (k : ℤ))) (hf₀ : (f₀ : ℍ → ℂ) = f) :
    let d := p - 1
    let t := cuspCoordinate p hp.pos
    let H := t ^ k * cuspQuotient f
    let c := (p : ℂ) ^ (-(12 : ℤ))
    H.1.order = (d : ℤ)*k-k ∧ H.2.order = -((d : ℤ)*k)-(p : ℤ)*k ∧
      H.1.leadingCoeff = (F.constantCoeff : ℂ) ∧
      H.2.leadingCoeff = c^k * (F.constantCoeff : ℂ) := by
  intro d t H c
  have hp₁ := hp.one_lt
  have hpd : (p : ℤ) = (d : ℤ) + 1 := by
    dsimp [d]; rw [Nat.cast_sub hp₁.le, Nat.cast_one]; omega
  let D := ell cuspComplexDelta
  let E := ell (PowerSeries.expand p hp.ne_zero cuspComplexDelta)
  let C := algebraMap ℂ CSeries c
  have hD := cuspDelta_specs p hp.pos
  have hDl : D.leadingCoeff = 1 := hD.2.1
  have hEl : E.leadingCoeff = 1 := hD.2.2.2
  have hD₀ : D ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp (hD.2.1.trans_ne one_ne_zero)
  have hE₀ : E ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp (hD.2.2.2.trans_ne one_ne_zero)
  have hc : c ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hC₀ : C ≠ 0 := ((algebraMap ℂ CSeries).injective.ne hc).trans_eq (map_zero _)
  have hCo : C.order = 0 := by
    dsimp only [C]; rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.order_single hc]
  have hCl : C.leadingCoeff = c := by
    dsimp only [C]; rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.leadingCoeff_of_single]
  let e := qExpansion 1 f₀
  let e' := PowerSeries.expand p hp.ne_zero e
  have he : e = complexSeries F := by rw [hF]; exact congrArg (qExpansion 1) hf₀
  have he₀ : e.constantCoeff = (F.constantCoeff : ℂ) := by rw [he, map_const_coeff]; rfl
  have he'₀ : e'.constantCoeff = (F.constantCoeff : ℂ) := by
    change (PowerSeries.expand p hp.ne_zero e).constantCoeff = _
    rw [PowerSeries.constantCoeff_expand, he₀]
  have ha' : (F.constantCoeff : ℂ) ≠ 0 := by exact_mod_cast ha
  obtain ⟨heo, hel⟩ := ell_constant e (he₀.trans_ne ha')
  obtain ⟨he'o, he'l⟩ := ell_constant e' (he'₀.trans_ne ha')
  have hN : ell e ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp (hel.trans_ne (he₀.trans_ne ha'))
  have hN' : ell e' ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp (he'l.trans_ne (he'₀.trans_ne ha'))
  have hT₁ := div_ne_zero hE₀ hD₀
  have hT₂ := div_ne_zero (mul_ne_zero hC₀ hD₀) hE₀
  have hQ₁ := div_ne_zero hN (pow_ne_zero k hD₀)
  have hQ₂ := div_ne_zero hN' (pow_ne_zero k hE₀)
  have hH : H = (E / D, C * D / E) ^ k * ((ell e, ell e') / (D, E) ^ k) := by
    dsimp only [H, t]
    rw [cuspCoordinate_pair, cuspQuotient, cuspD_pair p hp.pos,
      levelOne_cuspPair hp.pos f f₀ hf₀]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hH]
    change ((E / D)^k * (ell e / D^k)).order = _
    rw [HahnSeries.order_mul (pow_ne_zero _ hT₁) hQ₁, HahnSeries.order_pow,
      div_eq_mul_inv, HahnSeries.order_mul hE₀ (inv_ne_zero hD₀), laurent_order_inv hD₀,
      div_eq_mul_inv, HahnSeries.order_mul hN (inv_ne_zero (pow_ne_zero _ hD₀)),
      laurent_order_inv (pow_ne_zero _ hD₀), HahnSeries.order_pow, heo, hD.1, hD.2.2.1, hpd]
    simp only [nsmul_eq_mul]
    ring
  · rw [hH]
    change ((C * D / E)^k * (ell e' / E^k)).order = _
    rw [HahnSeries.order_mul (pow_ne_zero _ hT₂) hQ₂, HahnSeries.order_pow,
      div_eq_mul_inv, HahnSeries.order_mul (mul_ne_zero hC₀ hD₀) (inv_ne_zero hE₀),
      HahnSeries.order_mul hC₀ hD₀, laurent_order_inv hE₀, div_eq_mul_inv,
      HahnSeries.order_mul hN' (inv_ne_zero (pow_ne_zero _ hE₀)),
      laurent_order_inv (pow_ne_zero _ hE₀), HahnSeries.order_pow, he'o, hCo, hD.1, hD.2.2.1]
    simp only [nsmul_eq_mul]
    rw [hpd]
    ring
  · rw [hH]
    change ((E / D)^k * (ell e / D^k)).leadingCoeff = _
    simp only [div_eq_mul_inv, HahnSeries.leadingCoeff_mul, lc_pow, lc_inv _ hD₀,
      lc_inv _ (pow_ne_zero k hD₀), hDl, hEl, hel, he₀, inv_one, one_pow, mul_one, one_mul]
  · rw [hH]
    change ((C * D / E)^k * (ell e' / E^k)).leadingCoeff = _
    simp only [div_eq_mul_inv, HahnSeries.leadingCoeff_mul, lc_pow, lc_inv _ hE₀,
      lc_inv _ (pow_ne_zero k hE₀), hDl, hEl, hCl, he'l, he'₀, inv_one, one_pow, mul_one, one_mul]

set_option maxHeartbeats 1200000 in
private theorem cusp_coeff_units (p ℓ : ℕ) (hp : p.Prime) [Fact ℓ.Prime] (hne : p ≠ ℓ)
    (k : ℕ) (a L R : ℤ) (ha : (a : ZMod ℓ) ≠ 0)
    (hL : (L : ℂ) = (-1)^ (p-1) * (a : ℂ)^(p-1))
    (hR : (R : ℂ) * ((p : ℂ)^(-(12 : ℤ)))^(2*(p-1)*k+k) =
      (-1)^(p-1) * (((p : ℂ)^(-(12 : ℤ)))^k * (a : ℂ))^(p-1)) :
    IsUnit (L : ZMod ℓ) ∧ IsUnit (R : ZMod ℓ) := by
  have hLi : L = (-1 : ℤ)^(p-1) * a^(p-1) := by exact_mod_cast hL
  have hp₀ : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let x := (p : ℂ)^12
  have hx : x ≠ 0 := pow_ne_zero _ hp₀
  have hxi : (p : ℂ)^(-(12 : ℤ)) = x⁻¹ := zpow_neg _ _
  have hR' : (R : ℂ) / x^(2*(p-1)*k+k) =
      (-1)^(p-1) * ((a : ℂ)^(p-1) / x^(k*(p-1))) := by
    simpa only [hxi, inv_pow, mul_comm ((x^k)⁻¹) (a : ℂ), mul_pow, ← pow_mul,
      div_eq_mul_inv] using hR
  have he := (div_eq_iff (pow_ne_zero _ hx)).mp hR'
  have he' : (R : ℂ) = (-1)^(p-1) * (a : ℂ)^(p-1) * x^((p-1)*k+k) := by
    rw [he, show 2*(p-1)*k+k = k*(p-1) + ((p-1)*k+k) by ring, _root_.pow_add]
    field_simp
  have hRi : R = (-1 : ℤ)^(p-1) * a^(p-1) * ((p : ℤ)^12)^((p-1)*k+k) := by
    dsimp only [x] at he'
    exact_mod_cast he'
  have hpr : (p : ZMod ℓ) ≠ 0 := by
    intro h
    exact hne ((Nat.prime_dvd_prime_iff_eq (Fact.out : ℓ.Prime) hp).mp
      ((ZMod.natCast_eq_zero_iff p ℓ).mp h)).symm
  rw [hLi, hRi]
  push_cast
  exact ⟨(isUnit_one.neg.pow _).mul ((isUnit_iff_ne_zero.mpr ha).pow _),
    ((isUnit_one.neg.pow _).mul ((isUnit_iff_ne_zero.mpr ha).pow _)).mul
      ((isUnit_iff_ne_zero.mpr hpr).pow _ |>.pow _)⟩
end

section
open OMA.S_mo_124243 UpperHalfPlane
open PowerSeries HahnSeries
open scoped Polynomial BigOperators MatrixGroups ModularForm

private def laurentMap {K : Type*} [Field K] (r : ℤ →+* K) : LaurentSeries ℤ →+* LaurentSeries K :=
  IsLocalization.Away.lift (S := LaurentSeries ℤ) (PowerSeries.X : PowerSeries ℤ)
    (g := (HahnSeries.ofPowerSeries ℤ K).comp (PowerSeries.map r))
    (by change IsUnit (HahnSeries.ofPowerSeries ℤ K ((PowerSeries.map r) X))
        rw [PowerSeries.map_X, HahnSeries.ofPowerSeries_X]
        exact (HahnSeries.single_ne_zero one_ne_zero).isUnit)

private theorem laurentMap_ell {K : Type*} [Field K] (r : ℤ →+* K) (F : PowerSeries ℤ) :
    laurentMap r (ell F) = ell (F.map r) := by
  change laurentMap r (algebraMap (PowerSeries ℤ) (LaurentSeries ℤ) F) = _
  rw [laurentMap, IsLocalization.Away.lift_eq, RingHom.comp_apply]

private theorem laurentMap_injective {K : Type*} [Field K] (r : ℤ →+* K) (hr : Function.Injective r) :
    Function.Injective (laurentMap r) := by
  apply (injective_iff_map_eq_zero (laurentMap r)).mpr
  intro x hx
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (Submonoid.powers (X : PowerSeries ℤ)) x
  have he := congrArg (laurentMap r) h
  simp only [map_mul, hx, zero_mul] at he
  change 0 = laurentMap r (ell a) at he
  rw [laurentMap_ell] at he
  have ha : a = 0 := by
    apply PowerSeries.map_injective r hr
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_zero, map_zero]
    exact he.symm
  rw [ha, map_zero] at h
  exact (IsLocalization.map_units (LaurentSeries ℤ) s).mul_right_cancel (h.trans (zero_mul _).symm)

private theorem delta_laurent_units (p : ℕ) (hp : p ≠ 0) :
    ∃ U V : (LaurentSeries ℤ)ˣ, (U : LaurentSeries ℤ) = ell deltaSeries ∧
      (V : LaurentSeries ℤ) = ell (PowerSeries.expand p hp deltaSeries) := by
  have hX : IsUnit (ell (X : PowerSeries ℤ)) :=
    IsLocalization.Away.algebraMap_isUnit (S := LaurentSeries ℤ) (X : PowerSeries ℤ)
  have hD : IsUnit deltaUnitInt :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [deltaUnitInt_const]; exact isUnit_one)
  have hD₁ : IsUnit (ell deltaSeries) := by
    change IsUnit (HahnSeries.ofPowerSeries ℤ ℤ deltaSeries)
    rw [deltaSeries_factor, map_mul]
    exact hX.mul (hD.map (HahnSeries.ofPowerSeries ℤ ℤ))
  have hD₂ : IsUnit (ell (PowerSeries.expand p hp deltaSeries)) := by
    change IsUnit (HahnSeries.ofPowerSeries ℤ ℤ (PowerSeries.expand p hp deltaSeries))
    rw [deltaSeries_factor, map_mul, map_mul, PowerSeries.expand_X, map_pow]
    exact (hX.pow p).mul ((hD.map (PowerSeries.expand p hp)).map (HahnSeries.ofPowerSeries ℤ ℤ))
  obtain ⟨U, hU⟩ := hD₁
  obtain ⟨V, hV⟩ := hD₂
  exact ⟨U,V,hU,hV⟩

private theorem laurentMap_div_units {K : Type*} [Field K] (r : ℤ →+* K) (a : LaurentSeries ℤ)
    (u : (LaurentSeries ℤ)ˣ) :
    laurentMap r (a * ↑u⁻¹) = laurentMap r a / laurentMap r (u : LaurentSeries ℤ) := by
  rw [map_mul, div_eq_mul_inv]
  congr 1
  let v : (LaurentSeries K)ˣ := Units.map (laurentMap r) u
  change ((v⁻¹ : (LaurentSeries K)ˣ) : LaurentSeries K) = (v : LaurentSeries K)⁻¹
  exact Units.val_inv_eq_inv_val v

private theorem laurentMap_eval₂ {K : Type*} [Field K] (r : ℤ →+* K) (x : LaurentSeries ℤ) (Q : ℤ[X]) :
    laurentMap r (Polynomial.eval₂ (Int.castRingHom (LaurentSeries ℤ)) x Q) =
      Polynomial.eval₂ (Int.castRingHom (LaurentSeries K)) (laurentMap r x) Q := by
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

private theorem transport_charpoly (p ℓ : ℕ) (hp : p.Prime) [Fact ℓ.Prime] (k : ℕ)
    (f : ModularForm (Level p) (12 * (k : ℤ))) (F : PowerSeries ℤ)
    (hF : complexSeries F = qExpansion 1 f) (Q : ℕ → ℤ[X])
    (he : let d := p-1; let t := cuspCoordinate p hp.pos; let H := t^k * cuspQuotient f
          H.1^d + ∑ i ∈ Finset.range d,
            Polynomial.eval₂ (Int.castRingHom CSeries) t.1 (Q i) * H.1^i = 0) :
    let d := p-1
    let U := seriesInLaurent (firstDelta ℓ)
    let V := seriesInLaurent (secondDelta p ℓ hp.ne_zero)
    let z := seriesInLaurent (reduceSeries ℓ F)
    let t := V / U
    let h := t^k * (z / U^k)
    U ≠ 0 ∧ V ≠ 0 ∧
    h^d + ∑ i ∈ Finset.range d,
      Polynomial.eval₂ (Int.castRingHom (Laurent ℓ)) t (Q i) * h^i = 0 := by
  classical
  intro d U V z t h
  obtain ⟨u, v, hu, hv⟩ := delta_laurent_units p hp.ne_zero
  let T : LaurentSeries ℤ := (v : LaurentSeries ℤ) * ↑u⁻¹
  let H : LaurentSeries ℤ := T^k * (ell F * ↑(u^k)⁻¹)
  let cr := laurentMap (Int.castRingHom ℂ)
  let zr := laurentMap (Int.castRingHom (ZMod ℓ))
  have hcrT : cr T = (cuspCoordinate p hp.pos).1 := by
    change laurentMap _ ((v : LaurentSeries ℤ) * ↑u⁻¹) = _
    rw [laurentMap_div_units, hu, hv, laurentMap_ell, laurentMap_ell,
      PowerSeries.map_expand, cuspCoordinate_pair]
  have hcrH : cr H = (cuspCoordinate p hp.pos ^ k * cuspQuotient f).1 := by
    change laurentMap _ (T^k * (ell F * ↑(u^k)⁻¹)) = _
    rw [map_mul, map_pow, hcrT, laurentMap_div_units, Units.val_pow_eq_pow_val, map_pow, hu,
      laurentMap_ell, laurentMap_ell, hF, cuspQuotient, cuspD_pair p hp.pos]
    rfl
  have hzT : zr T = t := by
    change laurentMap _ ((v : LaurentSeries ℤ) * ↑u⁻¹) = _
    rw [laurentMap_div_units, hu, hv, laurentMap_ell, laurentMap_ell, PowerSeries.map_expand]
    rfl
  have hzH : zr H = h := by
    change laurentMap _ (T^k * (ell F * ↑(u^k)⁻¹)) = _
    rw [map_mul, map_pow, hzT, laurentMap_div_units, Units.val_pow_eq_pow_val, map_pow, hu,
      laurentMap_ell, laurentMap_ell]
    rfl
  change laurentMap (Int.castRingHom ℂ) T = _ at hcrT
  change laurentMap (Int.castRingHom ℂ) H = _ at hcrH
  change laurentMap (Int.castRingHom (ZMod ℓ)) T = _ at hzT
  change laurentMap (Int.castRingHom (ZMod ℓ)) H = _ at hzH
  have he' : H^d + ∑ i ∈ Finset.range d,
      Polynomial.eval₂ (Int.castRingHom (LaurentSeries ℤ)) T (Q i) * H^i = 0 := by
    apply laurentMap_injective (Int.castRingHom ℂ) Int.cast_injective
    simp only [map_add, map_pow, map_sum, map_mul, map_zero, laurentMap_eval₂,
      hcrT, hcrH]
    exact he
  have hu' : zr (u : LaurentSeries ℤ) = U := by
    change laurentMap _ (u : LaurentSeries ℤ) = _
    rw [hu, laurentMap_ell]
    rfl
  have hv' : zr (v : LaurentSeries ℤ) = V := by
    change laurentMap _ (v : LaurentSeries ℤ) = _
    rw [hv, laurentMap_ell, PowerSeries.map_expand]
    rfl
  refine ⟨hu' ▸ (u.isUnit.map zr).ne_zero, hv' ▸ (v.isUnit.map zr).ne_zero, ?_⟩
  have hm := congrArg zr he'
  change laurentMap _ _ = laurentMap _ _ at hm
  simp only [map_add, map_pow, map_sum, map_mul, map_zero, laurentMap_eval₂,
    hzT, hzH] at hm
  exact hm
end

section
open scoped Polynomial BigOperators

private theorem unshift_equation {K : Type*} [Field K] (U V z : K) (hU : U ≠ 0) (hV : V ≠ 0)
    (d k : ℕ) (Q : ℕ → ℤ[X])
    (he : let t := V/U; let h := t^k * (z/U^k)
          h^d + ∑ i ∈ Finset.range d, Polynomial.eval₂ (Int.castRingHom K) t (Q i) * h^i = 0) :
    z^d + ∑ i ∈ Finset.range d, (∑ n ∈ (Q i).support,
      ((Q i).coeff n : K) * (U ^ (2*(k*(d-i) : ℕ) - (n : ℤ)) *
        V ^ ((n : ℤ) - (k*(d-i) : ℕ)))) * z^i = 0 := by
  classical
  let t := V/U
  let W := (U/t)^k
  let H := t^k * (z/U^k)
  have ht : t ≠ 0 := div_ne_zero hV hU
  change H^d + ∑ i ∈ Finset.range d, Polynomial.eval₂ (Int.castRingHom K) t (Q i) * H^i = 0 at he
  have hz : W * H = z := by
    dsimp only [W, H]
    rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ ht), mul_div_cancel₀ _ (pow_ne_zero _ hU)]
  have he' := congrArg (fun x : K ↦ W^d*x) he
  simp only [mul_add, Finset.mul_sum, mul_zero, ← mul_pow, hz] at he'
  rw [← he']
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  let a := k*(d-i)
  have hw : W^d = W^i * W^(d-i) := by
    rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hi).le]
  have hstep (n : ℕ) : W^(d-i) * t^n = U^(2*(a : ℤ)-(n : ℤ)) * V^((n : ℤ)-(a : ℤ)) := by
    have e₁ : (2*(a : ℤ)-(n : ℤ)) = (a : ℤ) + ((a : ℤ)-(n : ℤ)) := by ring
    rw [e₁, zpow_add₀ hU, zpow_sub₀ hU, zpow_sub₀ hV]
    simp only [zpow_natCast]
    dsimp only [W, t, a]
    rw [← pow_mul, div_pow, div_pow, div_pow]
    field_simp
  rw [hw, Polynomial.eval₂_eq_sum, Polynomial.sum]
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [← hstep, ← hz, mul_pow]
  simp only [Int.coe_castRingHom]
  ring

private theorem split_delta_monomial {K : Type*} [Field K] (U V : K) (hU : U ≠ 0) (hV : V ≠ 0)
    (d a n : ℕ) :
    let x := U^(d+1)/V
    let y := V^(d+1)/U
    let m := U^(2*(a : ℤ)-(n : ℤ)) * V^((n : ℤ)-(a : ℤ))
    (a ≤ n → n ≤ 2*a → m = U^(2*a-n) * V^(n-a)) ∧
    (n < a → d*(a-n) ≤ a → m = U^(a-d*(a-n)) * x^(a-n)) ∧
    (2*a < n → d*(n-2*a) ≤ a → m = V^(a-d*(n-2*a)) * y^(n-2*a)) := by
  intro x y m
  refine ⟨?_, ?_, ?_⟩
  · intro h₁ h₂
    change U^_ * V^_ = _
    rw [← zpow_natCast U, ← zpow_natCast V, Nat.cast_sub h₁, Nat.cast_sub h₂, Nat.cast_mul, Nat.cast_ofNat]
  · intro hn hd
    let j := a-n
    change d*j ≤ a at hd
    have hj : (j : ℤ) = (a : ℤ)-(n : ℤ) := Nat.cast_sub hn.le
    change U^_ * V^_ = U^(a-d*j) * (U^(d+1)/V)^j
    rw [div_pow, ← pow_mul, div_eq_mul_inv, ← mul_assoc, ← pow_add, ← zpow_natCast U,
      ← zpow_natCast V, ← zpow_neg]
    congr 2 <;> push_cast [Nat.cast_sub hd] <;> rw [hj] <;> ring
  · intro hn hd
    let j := n-2*a
    change d*j ≤ a at hd
    have hj : (j : ℤ) = (n : ℤ)-2*(a : ℤ) := by
      rw [show j = n-2*a from rfl, Nat.cast_sub hn.le, Nat.cast_mul, Nat.cast_ofNat]
    change U^_ * V^_ = V^(a-d*j) * (V^(d+1)/U)^j
    rw [div_pow, ← pow_mul, div_eq_mul_inv, ← mul_assoc, ← pow_add, mul_comm _ ((U^j)⁻¹),
      ← zpow_natCast V, ← zpow_natCast U, ← zpow_neg]
    congr 2 <;> push_cast [Nat.cast_sub hd] <;> rw [hj] <;> ring

private theorem finite_buckets {K : Type*} [CommSemiring K] (s : Finset ℕ) (k : ℕ)
    (good : ℕ → Prop) [DecidablePred good] (e : ℕ → ℕ) (c : ℕ → K) (x : K) :
    (∑ j ∈ Finset.range k, (∑ n ∈ s, if good n ∧ e n = j then c n else 0) * x^j) =
      ∑ n ∈ s, if good n ∧ e n < k then c n * x^(e n) else 0 := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hg : good n
  · simp only [hg, true_and]
    by_cases he : e n < k
    · rw [if_pos he, Finset.sum_eq_single (e n)]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · exact fun hn' ↦ False.elim (hn' (Finset.mem_range.mpr he))
    · rw [if_neg he]
      apply Finset.sum_eq_zero
      intro j hj
      have hn : e n ≠ j := fun h ↦ he (h.symm ▸ Finset.mem_range.mp hj)
      exact if_neg hn
  · simp [hg]
end

section
open scoped Polynomial BigOperators

private theorem cusp_recover {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (u v : R) (z : K) {d k : ℕ} (hd : 0 < d)
    (hu : algebraMap R K u ≠ 0) (hv : algebraMap R K v ≠ 0) (Q : ℕ → ℤ[X])
    (hs : ∀ i < d, ∀ n, (Q i).coeff n ≠ 0 →
      let a := k*(d-i); d*a ≤ d*n+a ∧ d*n ≤ d*(2*a)+a)
    (he : let U := algebraMap R K u; let V := algebraMap R K v
      let t := V/U; let h := t^k * (z/U^k)
      h^d + ∑ i ∈ Finset.range d, Polynomial.eval₂ (Int.castRingHom K) t (Q i) * h^i = 0) :
    let U := algebraMap R K u
    let V := algebraMap R K v
    ∃ c : CuspEquation R K d k (U^(d+1)/V) (V^(d+1)/U) z,
      0 < k → c.leftLead = ((Q 0).coeff (k*d-k) : R) ∧
        c.rightLead = ((Q 0).coeff (2*k*d+k) : R) := by
  classical
  intro U V
  let x := U^(d+1)/V
  let y := V^(d+1)/U
  let a (i : ℕ) := k*(d-i)
  let s (i : ℕ) := (Q i).support
  let b (i n : ℕ) : R := (Q i).coeff n
  let bK (i n : ℕ) : K := (Q i).coeff n
  let l (i n : ℕ) := a i - n
  let r (i n : ℕ) := n - 2*a i
  let bL (i n : ℕ) : R := b i n * u^(a i-d*l i n)
  let bR (i n : ℕ) : R := b i n * v^(a i-d*r i n)
  let left (i j : ℕ) : R := ∑ n ∈ s i, if n < a i ∧ l i n = j then bL i n else 0
  let right (i j : ℕ) : R := ∑ n ∈ s i, if 2*a i < n ∧ r i n = j then bR i n else 0
  let c (i : ℕ) : R := ∑ n ∈ s i,
    if a i ≤ n ∧ n ≤ 2*a i then b i n * u^(2*a i-n) * v^(n-a i) else 0
  let leadL : R := if k = 0 then 0 else b 0 (k*d-k)
  let leadR : R := if k = 0 then 0 else b 0 (2*k*d+k)
  have hs' (i n : ℕ) (hi : i < d) (hn : n ∈ s i) :
      (n < a i → d*l i n ≤ a i) ∧ (2*a i < n → d*r i n ≤ a i) := by
    have hh := hs i hi n (Polynomial.mem_support_iff.mp hn)
    change d*a i ≤ d*n+a i ∧ d*n ≤ d*(2*a i)+a i at hh
    constructor
    · intro h
      dsimp only [l]; rw [Nat.mul_sub_left_distrib]; omega
    · intro h
      dsimp only [r]; rw [Nat.mul_sub_left_distrib]; omega
  have hi0 (i j : ℕ) (hi : i < d) (hj : d*j ≤ a i) :
      j ≤ k ∧ (0 < k → j = k → i = 0) := by
    have e : a i ≤ d*k := by dsimp only [a]; rw [mul_comm d k]; gcongr; omega
    have hle := (Nat.le_of_mul_le_mul_left (hj.trans e) hd)
    refine ⟨hle, ?_⟩
    intro hk heq
    rw [heq] at hj
    have h := Nat.le_of_mul_le_mul_left (by simpa only [a, mul_comm d k] using hj : k*d ≤ k*(d-i)) hk
    omega
  let A := algebraMap R K
  have hLeft (i : ℕ) :
      (∑ j ∈ Finset.range k, A (left i j) * x^j) =
        ∑ n ∈ s i, if n < a i ∧ l i n < k then A (bL i n) * x^(l i n) else 0 := by
    simp only [left, map_sum, apply_ite, map_zero]
    exact finite_buckets (s i) k (fun n ↦ n < a i) (l i) (fun n ↦ A (bL i n)) x
  have hRight (i : ℕ) :
      (∑ j ∈ Finset.range k, A (right i j) * y^j) =
        ∑ n ∈ s i, if 2*a i < n ∧ r i n < k then A (bR i n) * y^(r i n) else 0 := by
    simp only [right, map_sum, apply_ite, map_zero]
    exact finite_buckets (s i) k (fun n ↦ 2*a i < n) (r i) (fun n ↦ A (bR i n)) y
  let Xtop (i n : ℕ) : K := if n < a i ∧ l i n = k then A (bL i n) * x^k else 0
  let Ytop (i n : ℕ) : K := if 2*a i < n ∧ r i n = k then A (bR i n) * y^k else 0
  have hM (i : ℕ) (hi : i < d) :
      (∑ n ∈ s i, bK i n * (U^(2*(a i : ℤ)-(n : ℤ)) * V^((n : ℤ)-(a i : ℤ)))) =
      A (c i) + (∑ j ∈ Finset.range k, A (left i j) * x^j) +
        (∑ j ∈ Finset.range k, A (right i j) * y^j) +
        (∑ n ∈ s i, Xtop i n) + (∑ n ∈ s i, Ytop i n) := by
    rw [hLeft, hRight]
    simp only [c, map_sum, apply_ite, map_zero, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hB : A (b i n) = bK i n := map_intCast A _
    obtain ⟨hmC, hmL, hmR⟩ := split_delta_monomial U V hu hv d (a i) n
    obtain ⟨hbL, hbR⟩ := hs' i n hi hn
    by_cases hL : n < a i
    · have hh := (hi0 i _ hi (hbL hL)).1
      rw [hmL hL (hbL hL)]
      have hnR : ¬2*a i < n := by omega
      rcases lt_or_eq_of_le hh with ht | ht
      · simp [hL, hnR, Nat.not_le_of_lt hL, ht, ht.ne, Xtop, Ytop, bL, map_mul, hB, U, x, l, mul_assoc, A]
      · simp [hL, hnR, Nat.not_le_of_lt hL, ht, Xtop, Ytop, bL, map_mul, hB, U, x, l, mul_assoc, A]
    · by_cases hR : 2*a i < n
      · have hh := (hi0 i _ hi (hbR hR)).1
        rw [hmR hR (hbR hR)]
        rcases lt_or_eq_of_le hh with ht | ht
        · simp [hL, hR, Nat.not_le_of_lt hR, ht, ht.ne, Xtop, Ytop, bR, map_mul, hB, V, y, r, mul_assoc, A]
        · simp [hL, hR, Nat.not_le_of_lt hR, ht, Xtop, Ytop, bR, map_mul, hB, V, y, r, mul_assoc, A]
      · rw [hmC (Nat.le_of_not_gt hL) (Nat.le_of_not_gt hR)]
        simp [hL, hR, Nat.le_of_not_gt hL, Nat.le_of_not_gt hR, Xtop, Ytop, map_mul, hB, U, V, mul_assoc, A]
  have htopL :
      (∑ i ∈ Finset.range d, (∑ n ∈ s i, Xtop i n) * z^i) = A leadL * x^k := by
    by_cases hk : k = 0
    · subst k
      simp [Xtop, a, leadL]
    have hk' : 0 < k := Nat.pos_of_ne_zero hk
    have hsub : k*d - d*k = 0 := by rw [mul_comm k d, Nat.sub_self]
    rw [Finset.sum_eq_single 0]
    · rw [pow_zero, mul_one, Finset.sum_eq_single (k*d-k)]
      · have hh : k*d-k < k*d := Nat.sub_lt (Nat.mul_pos hk' hd) hk'
        have hh' : k*d-(k*d-k) = k := by
          have := Nat.le_mul_of_pos_right (n := k) hd
          omega
        simp [Xtop, bL, a, l, hh, hh', leadL, hk, hsub]
      · intro n hn hn'
        have hh : n < a 0 → l 0 n ≠ k := by
          dsimp [a,l]; omega
        exact if_neg (fun h ↦ hh h.1 h.2)
      · intro hh
        have hz : b 0 (k*d-k) = 0 := by
          change ((Q 0).coeff (k*d-k) : R) = _
          rw [Polynomial.notMem_support_iff.mp hh, Int.cast_zero]
        simp [Xtop, bL, hz]
    · intro i hi hi'
      apply mul_eq_zero_of_left
      apply Finset.sum_eq_zero
      intro n hn
      exact if_neg (fun e ↦ hi' ((hi0 i _ (Finset.mem_range.mp hi) ((hs' i n
        (Finset.mem_range.mp hi) hn).1 e.1)).2 hk' e.2))
    · exact fun h ↦ False.elim (h (Finset.mem_range.mpr hd))
  have htopR :
      (∑ i ∈ Finset.range d, (∑ n ∈ s i, Ytop i n) * z^i) = A leadR * y^k := by
    by_cases hk : k = 0
    · subst k
      simp [Ytop, a, r, leadR, Nat.pos_iff_ne_zero]
    have hk' : 0 < k := Nat.pos_of_ne_zero hk
    have hsub : k*d - d*k = 0 := by rw [mul_comm k d, Nat.sub_self]
    rw [Finset.sum_eq_single 0]
    · rw [pow_zero, mul_one, Finset.sum_eq_single (2*k*d+k)]
      · have hh : 2*(k*d) < 2*k*d+k := by rw [mul_assoc]; omega
        have hh' : 2*k*d+k - 2*(k*d) = k := by rw [mul_assoc]; omega
        simp [Ytop, bR, a, r, hh, hh', leadR, hk, hsub]
      · intro n hn hn'
        have hh : 2*a 0 < n → r 0 n ≠ k := by
          dsimp [a,r]; rw [mul_assoc 2 k d] at hn'; omega
        exact if_neg (fun h ↦ hh h.1 h.2)
      · intro hh
        have hz : b 0 (2*k*d+k) = 0 := by
          change ((Q 0).coeff (2*k*d+k) : R) = _
          rw [Polynomial.notMem_support_iff.mp hh, Int.cast_zero]
        simp [Ytop, bR, hz]
    · intro i hi hi'
      apply mul_eq_zero_of_left
      apply Finset.sum_eq_zero
      intro n hn
      exact if_neg (fun e ↦ hi' ((hi0 i _ (Finset.mem_range.mp hi) ((hs' i n
        (Finset.mem_range.mp hi) hn).2 e.1)).2 hk' e.2))
    · exact fun h ↦ False.elim (h (Finset.mem_range.mpr hd))
  refine ⟨⟨leadL, leadR, c, left, right, ?_, ?_⟩, ?_⟩
  · intro i j hi hj hh
    have H (n : ℕ) (hn : n ∈ s i) : ¬(n < a i ∧ l i n = j) ∧ ¬(2*a i < n ∧ r i n = j) := by
      have h : a i < d*j := by simpa [a, mul_comm k] using hh
      obtain ⟨h₁,h₂⟩ := hs' i n hi hn
      exact ⟨fun e ↦ (not_le_of_gt h) (e.2 ▸ h₁ e.1), fun e ↦ (not_le_of_gt h) (e.2 ▸ h₂ e.1)⟩
    exact ⟨Finset.sum_eq_zero (fun n hn ↦ if_neg (H n hn).1),
      Finset.sum_eq_zero (fun n hn ↦ if_neg (H n hn).2)⟩
  · have eq := unshift_equation U V z hu hv d k Q he
    have eq' := Finset.sum_congr rfl (fun i hi ↦ congrArg (· * z^i) (hM i (Finset.mem_range.mp hi)))
    rw [eq'] at eq
    simp only [add_mul, Finset.sum_add_distrib, htopL, htopR] at eq ⊢
    simpa only [add_assoc] using eq
  · intro hk
    simp [leadL, leadR, hk.ne', b]
end

section
open OMA.S_mo_124243 UpperHalfPlane PowerSeries
open scoped Polynomial MatrixGroups

set_option maxHeartbeats 1000000 in
private theorem cusp_relation (p ℓ : ℕ) (hp : p.Prime) [Fact ℓ.Prime] (hne : p ≠ ℓ)
    (k : ℕ) (f : ModularForm (Level p) (12 * (k : ℤ))) (F : PowerSeries ℤ)
    (hF : PowerSeries.map (Int.castRingHom ℂ) F = qExpansion 1 f) :
    ∃ c : CuspEquation (Base p ℓ hp.ne_zero) (Laurent ℓ) (p - 1) k
      (firstRatio p ℓ hp.ne_zero) (secondRatio p ℓ hp.ne_zero)
      (seriesInLaurent (reduceSeries ℓ F)),
      (0 < k → (p-1) ∣ k → PowerSeries.coeff 0 (reduceSeries ℓ F) ≠ 0 →
        (∃ f₀ : ModularForm 𝒮ℒ (12 * (k : ℤ)), (f₀ : ℍ → ℂ) = f) →
        IsUnit c.leftLead ∧ IsUnit c.rightLead) := by
  classical
  let d := p-1
  have hd : 0 < d := Nat.sub_pos_of_lt hp.one_lt
  by_cases hf : f = 0
  · have hF₀ : F = 0 := by
      apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
      rw [hF, hf, map_zero]
      change qExpansion 1 (0 : ℍ → ℂ) = 0
      exact qExpansion_zero 1
    refine ⟨⟨0, 0, 0, 0, 0, by simp, ?_⟩, ?_⟩
    · simp [hF₀, reduceSeries, seriesInLaurent, (show p - 1 ≠ 0 from hd.ne')]
    · simp [hF₀, reduceSeries]
  obtain ⟨Q, he, hbounds, hlead⟩ := cusp_charpoly p hp k f hf F hF
  obtain ⟨hU, hV, hZ⟩ := transport_charpoly p ℓ hp k f F hF Q he
  let B := Base p ℓ hp.ne_zero
  let u : B := ⟨firstDelta ℓ, Algebra.subset_adjoin (by simp [firstDelta, reduceSeries])⟩
  let v : B := ⟨secondDelta p ℓ hp.ne_zero,
    Algebra.subset_adjoin (by simp [secondDelta, firstDelta, reduceSeries])⟩
  have hdp : d + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  have hRecover := cusp_recover u v (seriesInLaurent (reduceSeries ℓ F)) hd hU hV Q hbounds hZ
  dsimp only at hRecover
  rw [hdp] at hRecover
  obtain ⟨c, hC⟩ := hRecover
  refine ⟨c, ?_⟩
  intro hk hdk hNZ h₀
  obtain ⟨f₀, hf₀⟩ := h₀
  let a := F.constantCoeff
  have ha : (a : ZMod ℓ) ≠ 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, reduceSeries, map_const_coeff] at hNZ
    exact hNZ
  have ha₀ : a ≠ 0 := fun h ↦ ha (by rw [h, Int.cast_zero])
  obtain ⟨m, hm⟩ := hdk
  change k = d*m at hm
  obtain ⟨hL, hR, hlc₁, hlc₂⟩ := cusp_shift_level_one p hp f F hF ha₀ f₀ hf₀
  have hmo : (k : ℤ) = (d : ℤ) * (m : ℤ) := by exact_mod_cast hm
  have hpd : (p : ℤ) = (d : ℤ) + 1 := by exact_mod_cast hdp.symm
  have hnL : ((k*d-k : ℕ) : ℤ) = (d : ℤ) * ((k : ℤ)-m) := by
    have hle : k ≤ k*d := Nat.le_mul_of_pos_right (n := k) hd
    push_cast [Nat.cast_sub hle]
    linarith only [hmo]
  have hnR : -((2*k*d+k : ℕ) : ℤ) = (d : ℤ) * (-2*(k : ℤ)-m) := by
    push_cast
    linarith only [hmo]
  have hL' : (cuspCoordinate p hp.pos^k * cuspQuotient f).1.order = (d : ℤ)*((k : ℤ)-m) := by
    rw [hL]
    linarith only [hmo]
  have hR' : (cuspCoordinate p hp.pos^k * cuspQuotient f).2.order = (d : ℤ)*(-2*(k : ℤ)-m) := by
    rw [hR, hpd]
    linarith only [hmo]
  obtain ⟨hQl, hQr⟩ := hlead ((k : ℤ)-m) (-2*(k : ℤ)-m) hL' hR' _ _ hnL hnR
  rw [hlc₁] at hQl
  rw [hlc₂] at hQr
  have hswap : 2*k*d+k = 2*d*k+k := by ring
  have hQr' : ((Q 0).coeff (2*k*d+k) : ℂ) * ((p : ℂ)^(-(12 : ℤ)))^(2*d*k+k) =
      (-1)^d * (((p : ℂ)^(-(12 : ℤ)))^k * (a : ℂ))^d := by rw [← hswap]; exact hQr
  obtain ⟨hl, hr⟩ := cusp_coeff_units p ℓ hp hne k a _ _ ha hQl hQr'
  obtain ⟨hCl,hCr⟩ := hC hk
  rw [hCl, hCr]
  exact ⟨by simpa only [map_intCast] using hl.map (algebraMap (ZMod ℓ) B),
    by simpa only [map_intCast] using hr.map (algebraMap (ZMod ℓ) B)⟩
end

private theorem bernoulli_scale (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ (k D : ℕ) (b : ℤ), 3 ≤ k ∧ Even k ∧ ℓ ∣ D ∧
      (b : ℚ) = (D : ℚ) * bernoulli k ∧ (b : ZMod ℓ) ≠ 0 := by
  have hℓ : ℓ.Prime := Fact.out
  let m := 2 * (ℓ - 1)
  let s := (Finset.range (2 * m + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * m)
  have hℓs : ℓ ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hℓ, ?_⟩
    · have := hℓ.two_le
      dsimp [m]
      omega
    · dsimp [m]
      exact ⟨4, by ring⟩
  let M := ∏ q ∈ s.erase ℓ, q
  let D := ℓ * M
  let C := ∑ q ∈ s.erase ℓ, ∏ r ∈ (s.erase ℓ).erase q, r
  obtain ⟨a, ha⟩ := Bernoulli.vonStaudt_clausen m
  change (a : ℚ) = bernoulli (2 * m) + ∑ q ∈ s, (1 : ℚ) / q at ha
  have hone : ∀ q ∈ s.erase ℓ, (M : ℚ) * (1 / q) =
      ((∏ r ∈ (s.erase ℓ).erase q, r : ℕ) : ℚ) := by
    intro q hq
    have hqpos : q.Prime := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2.1
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hqpos.ne_zero
    have hm : (∏ r ∈ (s.erase ℓ).erase q, r) * q = M :=
      Finset.prod_erase_mul _ _ hq
    rw [← hm, Nat.cast_mul]
    field_simp
  have hsum : (D : ℚ) * (∑ q ∈ s, 1 / (q : ℚ)) = (M : ℚ) + ℓ * (C : ℚ) := by
    rw [← Finset.sum_erase_add _ _ hℓs]
    simp only [D, Nat.cast_mul, mul_add, mul_assoc, Finset.mul_sum, hone, C, Nat.cast_sum]
    have hℓ0 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
    have hterm : (ℓ : ℚ) * ((M : ℚ) * (1 / ℓ)) = (M : ℚ) := by
      field_simp
    rw [hterm, add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun q hq => congrArg (fun t : ℚ => (ℓ : ℚ) * t) (hone q hq))
  let b : ℤ := (D : ℤ) * a - M - (ℓ : ℤ) * C
  refine ⟨2 * m, D, b, ?_, ⟨m, by ring⟩, dvd_mul_right _ _, ?_, ?_⟩
  · have := hℓ.two_le
    dsimp [m]
    omega
  · push_cast [b]
    linear_combination (D : ℚ) * ha + hsum
  · have hM : (M : ZMod ℓ) ≠ 0 := by
      simp only [M, Nat.cast_prod, Finset.prod_ne_zero_iff]
      intro q hq
      have hqp := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2.1
      have hneq := Finset.ne_of_mem_erase hq
      intro h
      have hd : ℓ ∣ q := by
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (q : ℤ) ℓ).mp (by simpa using h)
      exact hneq ((Nat.prime_dvd_prime_iff_eq hℓ hqp).mp hd).symm
    simpa [b, D] using hM

private theorem scaled_eisenstein (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ (k : ℕ) (f : ModularForm 𝒮ℒ (k : ℤ)) (F : PowerSeries ℤ) (a : ZMod ℓ),
      0 < k ∧ a ≠ 0 ∧ PowerSeries.map (Int.castRingHom ℂ) F = qExpansion 1 f ∧
      PowerSeries.map (Int.castRingHom (ZMod ℓ)) F = PowerSeries.C a := by
  obtain ⟨k, D, b, hk, he, hD, hb, hmod⟩ := bernoulli_scale ℓ
  let f : ModularForm 𝒮ℒ (k : ℤ) := (b : ℂ) • ModularForm.E hk
  let F : PowerSeries ℤ := PowerSeries.mk fun n =>
    if n = 0 then b else -(2 * (k : ℤ) * (D : ℤ)) * (ArithmeticFunction.sigma (k - 1) n : ℤ)
  refine ⟨k, f, F, b, by omega, hmod, ?_, ?_⟩
  · have hbC : (b : ℂ) = (D : ℂ) * (bernoulli k : ℂ) := by exact_mod_cast hb
    have hbC₀ : (b : ℂ) ≠ 0 := by
      exact_mod_cast show b ≠ 0 by intro h; subst b; simp at hmod
    have hB : (bernoulli k : ℂ) ≠ 0 := fun h => hbC₀ (by simp [hbC, h])
    ext n
    change (PowerSeries.coeff n) _ =
      (PowerSeries.coeff n) (qExpansion 1 ((b : ℂ) • (ModularForm.E hk : ℍ → ℂ)))
    rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_smul,
      EisensteinSeries.E_qExpansion_coeff hk he]
    by_cases hn : n = 0
    · subst n
      simp [F]
    · simp only [F, PowerSeries.coeff_map, PowerSeries.coeff_mk, hn, if_false, smul_eq_mul, Int.coe_castRingHom]
      push_cast
      rw [hbC]
      field_simp
  · obtain ⟨j, rfl⟩ := hD
    ext n
    by_cases hn : n = 0
    · subst n
      simp [F]
    · simp only [F, PowerSeries.coeff_map, PowerSeries.coeff_mk, hn, if_false,
        PowerSeries.coeff_C, map_mul, map_neg, Nat.cast_mul, Int.coe_castRingHom, Int.cast_natCast,
        ZMod.natCast_self, zero_mul, mul_zero, neg_zero]

private theorem level_le_one (p : ℕ) :
    Level p ≤ 𝒮ℒ := by
  rintro _ ⟨γ, _, rfl⟩
  exact ⟨γ, rfl⟩

private def restrictLevelOne (p : ℕ) {w : ℤ} (f : ModularForm 𝒮ℒ w) :
    ModularForm (Level p) w where
  toFun := f
  holo' := f.holo'
  slash_action_eq' γ hγ := f.slash_action_eq' γ (level_le_one p hγ)
  bdd_at_cusps' hc := f.bdd_at_cusps' (hc.mono (level_le_one p))

private theorem constant_reduction (p ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ (k : ℕ) (f : ModularForm (Level p) (12 * (k : ℤ)))
      (F : PowerSeries ℤ),
      0 < k ∧ PowerSeries.map (Int.castRingHom ℂ) F = qExpansion 1 f ∧
      (∃ f₀ : ModularForm 𝒮ℒ (12 * (k : ℤ)), (f₀ : ℍ → ℂ) = f) ∧
      ∃ a : ZMod ℓ, a ≠ 0 ∧ reduceSeries ℓ F = PowerSeries.C a := by
  obtain ⟨k, f, F, a, hk, ha, hF, hmod⟩ := scaled_eisenstein ℓ
  let f₀ : ModularForm 𝒮ℒ (12 * (k : ℤ)) := f.pow 12
  refine ⟨k, restrictLevelOne p f₀, F ^ 12, hk, ?_, ⟨f₀, rfl⟩, a ^ 12, pow_ne_zero _ ha, ?_⟩
  · change _ = qExpansion 1 f₀
    rw [map_pow, hF, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  · rw [reduceSeries, map_pow, hmod, ← map_pow]

private theorem constant_reduction_multiple (p ℓ d : ℕ) [Fact ℓ.Prime] (hd : 0 < d) :
    ∃ (k : ℕ) (f : ModularForm (Level p) (12 * (k : ℤ))) (F : PowerSeries ℤ),
      0 < k ∧ d ∣ k ∧ PowerSeries.map (Int.castRingHom ℂ) F = qExpansion 1 f ∧
      (∃ f₀ : ModularForm 𝒮ℒ (12 * (k : ℤ)), (f₀ : ℍ → ℂ) = f) ∧
      ∃ a : ZMod ℓ, a ≠ 0 ∧ reduceSeries ℓ F = PowerSeries.C a := by
  obtain ⟨k,f,F,hk,hF,⟨f₀,hf₀⟩,a,ha,hmod⟩ := constant_reduction p ℓ
  have hw : (d : ℤ) * (12 * (k : ℤ)) = 12 * ((d*k : ℕ) : ℤ) := by push_cast; ring
  let g := (f.pow d).mcast hw
  let g₀ := (f₀.pow d).mcast hw
  refine ⟨d*k,g,F^d,Nat.mul_pos hd hk,dvd_mul_right d k,?_,⟨g₀,?_⟩,a^d,pow_ne_zero _ ha,?_⟩
  · change _ = qExpansion 1 (f.pow d)
    rw [map_pow, hF, ModularForm.qExpansion_pow one_pos (gamma0_period p) f d]
  · change (⇑g₀ : ℍ → ℂ) = ⇑g
    simp only [g₀, g, ModularForm.coe_mcast, ModularForm.coe_pow, hf₀]
  · rw [show reduceSeries ℓ (F^d) = (reduceSeries ℓ F)^d from map_pow _ _ _, hmod, ← map_pow]

private theorem degree_sum_monomial_lt {R ι : Type*} [Semiring R]
    (s : Finset ι) (a : ι → R) (e : ι → ℕ) (n : ℕ) (h : ∀ i ∈ s, e i < n) :
    (∑ i ∈ s, Polynomial.monomial (e i) (a i)).degree < (n : WithBot ℕ) := by
  apply (Polynomial.degree_sum_le _ _).trans_lt
  refine (Finset.sup_lt_iff (by simp)).mpr ?_
  intro i hi
  exact (Polynomial.degree_monomial_le _ _).trans_lt (by exact_mod_cast h i hi)

private theorem integral_from_sum {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Nontrivial R] {n : ℕ} {z : S} (a : ℕ → R) (b : R) (hn : 0 < n)
    (h : z ^ n + (∑ i ∈ Finset.range n, algebraMap R S (a i) * z ^ i) +
      algebraMap R S b = 0) :
    IsIntegral R z := by
  let P : Polynomial R := ∑ i ∈ Finset.range n, Polynomial.monomial i (a i)
  refine ⟨Polynomial.X ^ n + (P + Polynomial.C b), Polynomial.monic_X_pow_add ?_, ?_⟩
  · apply (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact degree_sum_monomial_lt _ _ _ _ fun i hi => Finset.mem_range.mp hi
    · exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast hn)
  · change Polynomial.aeval z (Polynomial.X ^ n + (P + Polynomial.C b)) = 0
    simp only [P, map_add, map_pow, map_sum, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.aeval_monomial, ← add_assoc]
    exact h

private theorem integral_from_pair {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Nontrivial R] (x y : S) (t a b c : R) (u v : ℕ → R) {k : ℕ}
    (hk : 0 < k) (ha : IsUnit a) (hxy : x * y = algebraMap R S t)
    (h : algebraMap R S a * x ^ k + algebraMap R S b * y ^ k +
      (∑ i ∈ Finset.range k, algebraMap R S (u i) * x ^ i) +
      (∑ i ∈ Finset.range k, algebraMap R S (v i) * y ^ i) + algebraMap R S c = 0) :
    IsIntegral R x := by
  obtain ⟨aUnit, rfl⟩ := ha
  let aInv : R := ↑aUnit⁻¹
  let P : Polynomial R :=
    Polynomial.C (aInv * b * t ^ k) +
    (∑ i ∈ Finset.range k, Polynomial.monomial (k + i) (aInv * u i)) +
    (∑ i ∈ Finset.range k, Polynomial.monomial (k - i) (aInv * v i * t ^ i)) +
    Polynomial.monomial k (aInv * c)
  refine ⟨Polynomial.X ^ (k + k) + P, Polynomial.monic_X_pow_add ?_, ?_⟩
  · dsimp only [P]
    have hleft := degree_sum_monomial_lt (Finset.range k) (fun i => aInv * u i)
      (fun i => k + i) (k + k) fun i hi => Nat.add_lt_add_left (Finset.mem_range.mp hi) k
    have hright := degree_sum_monomial_lt (Finset.range k) (fun i => aInv * v i * t ^ i)
      (fun i => k - i) (k + k) (by intro i hi; omega)
    have hconstant : (Polynomial.C (aInv * b * t ^ k)).degree < (k + k : ℕ) :=
      Polynomial.degree_C_le.trans_lt (by exact_mod_cast (show 0 < k + k by omega))
    have hc : (Polynomial.monomial k (aInv * c)).degree < (k + k : ℕ) :=
      (Polynomial.degree_monomial_le _ _).trans_lt (by exact_mod_cast (show k < k + k by omega))
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt
      ((Polynomial.degree_add_le _ _).trans_lt (max_lt
        ((Polynomial.degree_add_le _ _).trans_lt (max_lt hconstant hleft)) hright)) hc)
  · have hpower (i : ℕ) (hi : i ≤ k) :
        x ^ k * y ^ i = algebraMap R S (t ^ i) * x ^ (k - i) := by
      rw [map_pow, ← hxy, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_of_le hi]
    have hunit : algebraMap R S aInv * algebraMap R S (↑aUnit : R) = 1 := by
      rw [← map_mul]
      simp [aInv]
    have htop : algebraMap R S aInv * x ^ k *
        (algebraMap R S (↑aUnit : R) * x ^ k) = x ^ (k + k) := by
      rw [pow_add]
      calc
        _ = (algebraMap R S aInv * algebraMap R S (↑aUnit : R)) * (x ^ k * x ^ k) := by ring
        _ = _ := by rw [hunit, one_mul]
    have hreverse (i : ℕ) (hi : i ≤ k) (r : R) :
        algebraMap R S aInv * x ^ k * (algebraMap R S r * y ^ i) =
          algebraMap R S (aInv * r * t ^ i) * x ^ (k - i) := by
      rw [map_mul, map_mul, mul_assoc ((algebraMap R S) aInv * (algebraMap R S) r),
        ← hpower i hi]
      ring
    have hforward (i : ℕ) :
        algebraMap R S aInv * x ^ k * (algebraMap R S (u i) * x ^ i) =
          algebraMap R S (aInv * u i) * x ^ (k + i) := by
      rw [map_mul, pow_add]
      ring
    have hm := congrArg (fun z : S => algebraMap R S aInv * x ^ k * z) h
    simp only [mul_zero, mul_add, Finset.mul_sum] at hm
    rw [htop, hreverse k le_rfl, Nat.sub_self, pow_zero, mul_one] at hm
    simp_rw [hforward] at hm
    have hvsum :
        (∑ i ∈ Finset.range k, algebraMap R S aInv * x ^ k *
          (algebraMap R S (v i) * y ^ i)) =
        ∑ i ∈ Finset.range k, algebraMap R S (aInv * v i * t ^ i) * x ^ (k - i) := by
      apply Finset.sum_congr rfl
      exact fun i hi => hreverse i (Finset.mem_range.mp hi).le (v i)
    rw [hvsum] at hm
    change Polynomial.aeval x (Polynomial.X ^ (k + k) + P) = 0
    simp only [P, map_add, map_pow, map_sum, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.aeval_monomial, ← add_assoc]
    convert hm using 1
    simp only [map_mul]
    ring


private theorem CuspEquation.of_constant
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Nontrivial R]
    {d k : ℕ} {x y z : S} (a t : R)
    (c : CuspEquation R S d k x y z) (hz : z = algebraMap R S a)
    (hk : 0 < k) (hxy : x * y = algebraMap R S t)
    (hl : IsUnit c.leftLead) (hr : IsUnit c.rightLead) :
    IsIntegral R x ∧ IsIntegral R y := by
  subst z
  let left j := ∑ i ∈ Finset.range d, c.left i j * a ^ i
  let right j := ∑ i ∈ Finset.range d, c.right i j * a ^ i
  let constant := a ^ d + ∑ i ∈ Finset.range d, c.center i * a ^ i
  have rearrange (coeff : ℕ → ℕ → R) (q : S) :
      (∑ i ∈ Finset.range d, (∑ j ∈ Finset.range k,
        algebraMap R S (coeff i j) * q ^ j) * (algebraMap R S a) ^ i) =
      ∑ j ∈ Finset.range k, algebraMap R S (∑ i ∈ Finset.range d, coeff i j * a ^ i) * q ^ j := by
    simp only [map_sum, map_mul, map_pow, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have heq :
      algebraMap R S c.leftLead * x ^ k + algebraMap R S c.rightLead * y ^ k +
        (∑ j ∈ Finset.range k, algebraMap R S (left j) * x ^ j) +
        (∑ j ∈ Finset.range k, algebraMap R S (right j) * y ^ j) +
        algebraMap R S constant = 0 := by
    have h := c.equation
    simp only [add_mul, Finset.sum_add_distrib] at h
    rw [rearrange c.left x, rearrange c.right y] at h
    change (algebraMap R S a) ^ d +
      ((∑ i ∈ Finset.range d, algebraMap R S (c.center i) * (algebraMap R S a) ^ i) +
        (∑ j ∈ Finset.range k, algebraMap R S (left j) * x ^ j) +
        (∑ j ∈ Finset.range k, algebraMap R S (right j) * y ^ j)) +
        algebraMap R S c.leftLead * x ^ k + algebraMap R S c.rightLead * y ^ k = 0 at h
    have hconst : algebraMap R S constant = (algebraMap R S a) ^ d +
        ∑ i ∈ Finset.range d, algebraMap R S (c.center i) * (algebraMap R S a) ^ i := by
      simp only [constant, map_add, map_sum, map_mul, map_pow]
    rw [hconst]
    linear_combination h
  refine ⟨integral_from_pair x y t _ _ _ left right hk hl hxy heq, ?_⟩
  refine integral_from_pair y x t c.rightLead c.leftLead constant right left hk hr
    (by rwa [mul_comm]) ?_
  linear_combination heq

private theorem CuspEquation.of_integral_ratios
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Nontrivial S]
    {d k : ℕ} {x y z : S} (c : CuspEquation R S d k x y z)
    (hd : 0 < d) (hx : IsIntegral R x) (hy : IsIntegral R y) :
    IsIntegral R z := by
  let A := integralClosure R S
  let ax : A := ⟨x, hx⟩
  let ay : A := ⟨y, hy⟩
  let a (i : ℕ) : A := algebraMap R A (c.center i) +
    (∑ j ∈ Finset.range k, algebraMap R A (c.left i j) * ax ^ j) +
    (∑ j ∈ Finset.range k, algebraMap R A (c.right i j) * ay ^ j)
  let b : A := algebraMap R A c.leftLead * ax ^ k + algebraMap R A c.rightLead * ay ^ k
  have hax : algebraMap A S ax = x := rfl
  have hay : algebraMap A S ay = y := rfl
  have h : IsIntegral A z := integral_from_sum a b hd (by
    simpa only [a, b, map_add, map_sum, map_mul, map_pow, hax, hay,
      ← IsScalarTower.algebraMap_apply R A S, ← add_assoc] using c.equation)
  exact isIntegral_trans z h

private theorem firstDelta_coeff_one (ℓ : ℕ) : PowerSeries.coeff 1 (firstDelta ℓ) = 1 := by
  simp only [firstDelta, reduceSeries, PowerSeries.coeff_map, deltaSeries, PowerSeries.coeff_mk]
  rw [mul_comm, show (1 : ℕ) = 0 + 1 by rfl, Polynomial.coeff_mul_X, ← Polynomial.constantCoeff_apply]
  have hX : Polynomial.constantCoeff (Polynomial.X : Polynomial ℤ) = 0 := by
    simp [Polynomial.constantCoeff_apply]
  simp [← Polynomial.constantCoeff_apply, hX]

private theorem ratio_integral (p ℓ : ℕ) (hp : p.Prime) [Fact ℓ.Prime] (hne : p ≠ ℓ) :
    IsIntegral (Base p ℓ hp.ne_zero) (firstRatio p ℓ hp.ne_zero) ∧
      IsIntegral (Base p ℓ hp.ne_zero) (secondRatio p ℓ hp.ne_zero) := by
  let B := Base p ℓ hp.ne_zero
  let u : B := ⟨firstDelta ℓ, Algebra.subset_adjoin (by simp [firstDelta, reduceSeries])⟩
  let v : B := ⟨secondDelta p ℓ hp.ne_zero,
    Algebra.subset_adjoin (by simp [secondDelta, firstDelta, reduceSeries])⟩
  have hu : seriesInLaurent (firstDelta ℓ) ≠ 0 := by
    intro h
    have hz : firstDelta ℓ = 0 := HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      (by simpa only [map_zero, seriesInLaurent, LaurentSeries.coe_algebraMap] using h)
    have hc := congrArg (PowerSeries.coeff 1) hz
    simp [firstDelta_coeff_one] at hc
  have hv : seriesInLaurent (secondDelta p ℓ hp.ne_zero) ≠ 0 := by
    intro h
    have hz : secondDelta p ℓ hp.ne_zero = 0 := HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      (by simpa only [map_zero, seriesInLaurent, LaurentSeries.coe_algebraMap] using h)
    have hc := congrArg (PowerSeries.coeff (p * 1)) hz
    simp only [secondDelta, PowerSeries.coeff_expand_mul, firstDelta_coeff_one, map_zero] at hc
    exact one_ne_zero hc
  have hxy : firstRatio p ℓ hp.ne_zero * secondRatio p ℓ hp.ne_zero =
      algebraMap B (Laurent ℓ) ((u * v) ^ (p - 1)) := by
    simp only [firstRatio, secondRatio, map_mul, map_pow]
    change seriesInLaurent (firstDelta ℓ) ^ p / seriesInLaurent (secondDelta p ℓ hp.ne_zero) *
      (seriesInLaurent (secondDelta p ℓ hp.ne_zero) ^ p / seriesInLaurent (firstDelta ℓ)) =
      (seriesInLaurent (firstDelta ℓ) * seriesInLaurent (secondDelta p ℓ hp.ne_zero)) ^ (p - 1)
    have step (q : Laurent ℓ) : q ^ p = q ^ (p - 1) * q := by
      rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
    simp only [step, mul_pow]
    field_simp
  obtain ⟨k, f, F, hk, hdk, hF, h₀, a, ha, hmod⟩ :=
    constant_reduction_multiple p ℓ (p - 1) (Nat.sub_pos_of_lt hp.one_lt)
  obtain ⟨c, hlead⟩ := cusp_relation p ℓ hp hne k f F hF
  have hcoeff : PowerSeries.coeff 0 (reduceSeries ℓ F) ≠ 0 := by
    simpa [hmod] using ha
  obtain ⟨hl, hr⟩ := hlead hk hdk hcoeff h₀
  let aB : B := algebraMap (ZMod ℓ) B a
  have hs : seriesInLaurent (reduceSeries ℓ F) = algebraMap B (Laurent ℓ) aB := by
    rw [hmod]
    rfl
  exact c.of_constant aB _ hs hk hxy hl hr

theorem OMA.solution : type_of% @OMA.S_mo_124243.main := by
  intro p ℓ hp hℓ hne g hg
  letI : Fact ℓ.Prime := ⟨hℓ⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let B := Base p ℓ hp.ne_zero
  obtain ⟨hx, hy⟩ := ratio_integral p ℓ hp hne
  let A : Subalgebra (ZMod ℓ) (Series ℓ) :=
    (integralClosure B (Series ℓ)).restrictScalars (ZMod ℓ)
  suffices h : modularPowerSeries p ℓ ≤ A from h hg
  apply Algebra.adjoin_le
  rintro _ ⟨k, f, F, hF, rfl⟩
  change IsIntegral B (reduceSeries ℓ F)
  apply IsIntegral.of_pow (n := 12) (by decide)
  let f₁ : ModularForm (Level p) (12 * (k : ℤ)) := f.pow 12
  have hF₁ : PowerSeries.map (Int.castRingHom ℂ) (F ^ 12) = qExpansion 1 f₁ := by
    rw [map_pow, hF, ModularForm.qExpansion_pow one_pos (gamma0_period p) f 12]
  obtain ⟨c, _⟩ := cusp_relation p ℓ hp hne k f₁ (F ^ 12) hF₁
  have hd : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hi := c.of_integral_ratios hd hx hy
  apply IsIntegral.tower_bot (A := Series ℓ) (B := Laurent ℓ) HahnSeries.ofPowerSeries_injective
  simpa only [seriesInLaurent, reduceSeries, map_pow] using hi
