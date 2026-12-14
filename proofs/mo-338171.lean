import OMAStatements.S_mo_338171

-- Crux (existence in the Weierstrass uniformization used in the source):
-- ∀ a b : ℂ, a ^ 3 - 27 * b ^ 2 ≠ 0 →
--   ∃ M : PeriodPair, M.g₂ = a ∧ M.g₃ = b.

open OMA.S_mo_338171
open scoped Topology MatrixGroups ModularForm Manifold
open Set Filter UpperHalfPlane ModularForm EisensteinSeries

private theorem eisenstein_tendsto_one {k : ℕ} (hk : 3 ≤ k) (he : Even k) :
    Tendsto (E hk : ℍ → ℂ) atImInfty (𝓝 1) := by
  have hA := ModularFormClass.analyticAt_cuspFunction_zero (E hk) zero_lt_one one_mem_strictPeriods_SL
  have hv : cuspFunction 1 (E hk) 0 = 1 := by
    simpa [qExpansion_coeff] using E_qExpansion_coeff_zero hk he
  rw [← hv]
  apply (hA.continuousAt.tendsto.comp (qParam_tendsto_atImInfty zero_lt_one)).congr
  intro τ
  exact SlashInvariantFormClass.eq_cuspFunction (E hk) τ one_mem_strictPeriods_SL one_ne_zero

private theorem exists_eisenstein_relation (a b : ℂ) (hab : a ^ 3 - 27 * b ^ 2 ≠ 0) :
    ∃ τ : ℍ, (27 * b ^ 2) * E₄ τ ^ 3 = a ^ 3 * E₆ τ ^ 2 := by
  -- If F has no zero, the discriminant divided by F is a weight-zero modular form.
  let F : ModularForm 𝒮ℒ 12 :=
    (27 * b ^ 2) • ModularForm.mcast (by decide) (E₄.pow 3) -
      a ^ 3 • ModularForm.mcast (by decide) (E₆.pow 2)
  have hF (τ : ℍ) : F τ = (27 * b ^ 2) * E₄ τ ^ 3 - a ^ 3 * E₆ τ ^ 2 := by
    simp only [F, ModularForm.sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ModularForm.coe_mcast, ModularForm.coe_pow, Pi.pow_apply]
  by_contra! h
  have hn (τ : ℍ) : F τ ≠ 0 := by rw [hF]; exact sub_ne_zero.mpr (h τ)
  have hlim : Tendsto (F : ℍ → ℂ) atImInfty (𝓝 (27 * b ^ 2 - a ^ 3)) := by
    rw [show (F : ℍ → ℂ) = _ from funext hF]
    simpa only [one_pow, mul_one] using
      (((eisenstein_tendsto_one (by decide : 3 ≤ 4) (by decide)).pow 3).const_mul (27 * b ^ 2)).sub
        (((eisenstein_tendsto_one (by decide : 3 ≤ 6) (by decide)).pow 2).const_mul (a ^ 3))
  have hlim' : Tendsto (fun τ => ModularForm.discriminant τ / F τ) atImInfty (𝓝 0) := by
    have hne : 27 * b ^ 2 - a ^ 3 ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hab).symm
    change Tendsto (ModularForm.discriminant / (F : ℍ → ℂ)) atImInfty (𝓝 0)
    simpa only [zero_div] using (ModularForm.discriminant_isZeroAtImInfty.div hlim hne)
  have hslash (γ : SL(2, ℤ)) :
      (fun τ => ModularForm.discriminant τ / F τ) ∣[(0 : ℤ)] γ =
        (fun τ => ModularForm.discriminant τ / F τ) := by
    have hγ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
    change (⇑CuspForm.discriminant / ⇑F) ∣[(12 - 12 : ℤ)] γ = ⇑CuspForm.discriminant / ⇑F
    simp_rw [div_slash_SL2, SL_slash, SlashInvariantForm.slash_action_eqn _ _ hγ]
  let j : ModularForm 𝒮ℒ 0 :=
    { toFun := fun τ => ModularForm.discriminant τ / F τ
      slash_action_eq' := fun _ ⟨γ, hγ⟩ => hγ ▸ hslash γ
      holo' := CuspForm.discriminant.holo'.div F.holo' hn
      bdd_at_cusps' := by
        intro c hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [hslash γ]
        exact IsZeroAtImInfty.isBoundedAtImInfty hlim' }
  obtain ⟨d, hd⟩ := ModularFormClass.levelOne_weight_zero_const j
  have hzero : d = 0 := by
    have hj : Tendsto (j : ℍ → ℂ) atImInfty (𝓝 d) := by
      rw [hd]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hj hlim'
  have hval := congrFun hd UpperHalfPlane.I
  change ModularForm.discriminant UpperHalfPlane.I / F UpperHalfPlane.I = d at hval
  exact (div_ne_zero (ModularForm.discriminant_ne_zero _) (hn _)) (hval.trans hzero)

private noncomputable def standardPeriods (τ : ℍ) : PeriodPair where
  ω₁ := 1
  ω₂ := τ
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, zero_mul, mul_zero, zero_add,
      add_zero, Complex.zero_im] at him
    have ht := (mul_eq_zero.mp him).resolve_right τ.2.ne'
    subst t
    simpa using h

private theorem standardPeriods_G (τ : ℍ) {k : ℕ} (hk : 3 ≤ k) :
    (standardPeriods τ).G k = 2 * riemannZeta k * E hk τ := by
  let e : (Fin 2 → ℤ) ≃ (standardPeriods τ).lattice :=
    (finTwoArrowEquiv ℤ).trans ((Equiv.prodComm ℤ ℤ).trans
      (standardPeriods τ).latticeEquivProd.symm.toEquiv)
  unfold PeriodPair.G
  rw [← e.tsum_eq]
  calc
    _ = ∑' v : Fin 2 → ℤ, eisSummand k v τ := by
      apply tsum_congr
      intro v
      change (((standardPeriods τ).latticeEquivProd.symm (v 1, v 0) : ℂ) ^ k)⁻¹ = _
      rw [PeriodPair.latticeEquiv_symm_apply]
      simp [standardPeriods, eisSummand, zpow_neg, add_comm]
    _ = riemannZeta k * eisensteinSeries (N := 1) 0 k τ :=
      tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk τ
    _ = _ := by
      change _ = 2 * riemannZeta k * ((1 / 2 : ℂ) * eisensteinSeries 0 k τ)
      ring

private theorem standardPeriods_g₂ (τ : ℍ) :
    (standardPeriods τ).g₂ = (4 / 3) * (Real.pi : ℂ) ^ 4 * E₄ τ := by
  rw [PeriodPair.g₂, standardPeriods_G τ (by decide), Nat.cast_ofNat, riemannZeta_four]
  ring

private theorem standardPeriods_g₃ (τ : ℍ) :
    (standardPeriods τ).g₃ = (8 / 27) * (Real.pi : ℂ) ^ 6 * E₆ τ := by
  have hz : riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 := by
    have h := riemannZeta_two_mul_nat (k := 3) (by decide)
    norm_num [show bernoulli 6 = 1 / 42 by decide +kernel] at h
    linear_combination h
  rw [PeriodPair.g₃, standardPeriods_G τ (by decide), Nat.cast_ofNat, hz]
  ring

private theorem lattice_G_mul (M L : PeriodPair) {c : ℂ} (hc : c ≠ 0)
    (h : (L.lattice : Set ℂ) = (fun z : ℂ => c * z) '' (M.lattice : Set ℂ))
    (n : ℕ) : L.G n = (c ^ n)⁻¹ * M.G n := by
  let f : M.lattice → L.lattice := fun z => ⟨c * (z : ℂ), by
    change c * (z : ℂ) ∈ (L.lattice : Set ℂ)
    rw [h]
    exact ⟨z, z.2, rfl⟩⟩
  let e : M.lattice ≃ L.lattice := Equiv.ofBijective f ⟨by
    intro x y hxy
    exact Subtype.ext (mul_left_cancel₀ hc (congrArg Subtype.val hxy)), by
    intro z
    have hz : (z : ℂ) ∈ (L.lattice : Set ℂ) := z.2
    rw [h] at hz
    obtain ⟨w, hw, he⟩ := hz
    exact ⟨⟨w, hw⟩, Subtype.ext he⟩⟩
  unfold PeriodPair.G
  rw [← e.tsum_eq (fun z : L.lattice => ((z : ℂ) ^ n)⁻¹), ← tsum_mul_left]
  apply tsum_congr
  intro z
  change ((c * (z : ℂ)) ^ n)⁻¹ = (c ^ n)⁻¹ * ((z : ℂ) ^ n)⁻¹
  rw [mul_pow, mul_inv]

private noncomputable def scalePeriods (M : PeriodPair) (c : ℂ) (hc : c ≠ 0) : PeriodPair where
  ω₁ := c * M.ω₁
  ω₂ := c * M.ω₂
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    apply LinearIndependent.pair_iff.mp M.indep s t
    apply mul_left_cancel₀ hc
    simp only [Complex.real_smul, mul_zero] at h ⊢
    linear_combination h

private theorem scalePeriods_lattice (M : PeriodPair) (c : ℂ) (hc : c ≠ 0) :
    ((scalePeriods M c hc).lattice : Set ℂ) = (fun z : ℂ => c * z) '' (M.lattice : Set ℂ) := by
  ext z
  change z ∈ (scalePeriods M c hc).lattice ↔ _
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, h⟩
    refine ⟨_, PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩, ?_⟩
    dsimp [scalePeriods] at h
    linear_combination h
  · rintro ⟨w, hw, h⟩
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
    refine ⟨m, n, ?_⟩
    dsimp [scalePeriods] at h ⊢
    linear_combination h

private theorem rescale_invariants (M : PeriodPair) (a b : ℂ)
    (hM : M.g₂ ^ 3 - 27 * M.g₃ ^ 2 ≠ 0) (hab : a ^ 3 - 27 * b ^ 2 ≠ 0)
    (hrel : b ^ 2 * M.g₂ ^ 3 = a ^ 3 * M.g₃ ^ 2) :
    ∃ L : PeriodPair, L.g₂ = a ∧ L.g₃ = b := by
  suffices ∃ s : ℂ, s ≠ 0 ∧ s ^ 4 * M.g₂ = a ∧ s ^ 6 * M.g₃ = b by
    obtain ⟨s, hs, h₂, h₃⟩ := this
    let L := scalePeriods M s⁻¹ (inv_ne_zero hs)
    have hL := scalePeriods_lattice M s⁻¹ (inv_ne_zero hs)
    refine ⟨L, ?_, ?_⟩
    · simp only [PeriodPair.g₂] at h₂ ⊢
      rw [lattice_G_mul M L (inv_ne_zero hs) hL, inv_pow, inv_inv, ← h₂]
      ring
    · simp only [PeriodPair.g₃] at h₃ ⊢
      rw [lattice_G_mul M L (inv_ne_zero hs) hL, inv_pow, inv_inv, ← h₃]
      ring
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by rintro rfl; simp [ha] at hab
    have h₂ : M.g₂ = 0 := by
      simpa [ha, hb, pow_eq_zero_iff] using hrel
    have h₃ : M.g₃ ≠ 0 := by
      intro h₃
      simp [h₂, h₃] at hM
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (b / M.g₃) (by decide : 0 < 6)
    have hs0 : s ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide : 6 ≠ 0)] at hs
      exact (div_ne_zero hb h₃) hs.symm
    exact ⟨s, hs0, by simp [h₂, ha], by rw [hs, div_mul_cancel₀ _ h₃]⟩
  by_cases hb : b = 0
  · have h₃ : M.g₃ = 0 := by
      simpa [hb, ha, pow_eq_zero_iff] using hrel.symm
    have h₂ : M.g₂ ≠ 0 := by
      intro h₂
      simp [h₂, h₃] at hM
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (a / M.g₂) (by decide : 0 < 4)
    have hs0 : s ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide : 4 ≠ 0)] at hs
      exact (div_ne_zero ha h₂) hs.symm
    exact ⟨s, hs0, by rw [hs, div_mul_cancel₀ _ h₂], by simp [h₃, hb]⟩
  have h₂ : M.g₂ ≠ 0 := by
    intro h₂
    have h₃ : M.g₃ = 0 := by simpa [h₂, ha, pow_eq_zero_iff] using hrel.symm
    simp [h₂, h₃] at hM
  have h₃ : M.g₃ ≠ 0 := by
    intro h₃
    exact h₂ (by simpa [h₃, hb, pow_eq_zero_iff] using hrel)
  let x := a / M.g₂
  let y := b / M.g₃
  have hx : x ≠ 0 := div_ne_zero ha h₂
  have hy : y ≠ 0 := div_ne_zero hb h₃
  have hxy : x ^ 3 = y ^ 2 := by
    dsimp [x, y]
    rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero _ h₂) (pow_ne_zero _ h₃)]
    exact hrel.symm
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (y / x) (by decide : 0 < 2)
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hs
    exact (div_ne_zero hy hx) hs.symm
  have h4 : s ^ 4 = x := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hs, div_pow, ← hxy]
    apply (div_eq_iff (pow_ne_zero _ hx)).2
    ring
  have h6 : s ^ 6 = y := by
    rw [show (6 : ℕ) = 2 + 4 by decide, pow_add, hs, h4, div_mul_cancel₀ _ hx]
  exact ⟨s, hs0, by rw [h4, div_mul_cancel₀ _ h₂], by rw [h6, div_mul_cancel₀ _ h₃]⟩

private theorem exists_lattice_invariants (a b : ℂ) (h : a ^ 3 - 27 * b ^ 2 ≠ 0) :
    ∃ M : PeriodPair, M.g₂ = a ∧ M.g₃ = b := by
  obtain ⟨τ, hτ⟩ := exists_eisenstein_relation a b h
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine rescale_invariants (standardPeriods τ) a b ?_ h ?_
  · rw [standardPeriods_g₂, standardPeriods_g₃]
    intro hzero
    apply ModularForm.discriminant_ne_zero τ
    have heq : ((4 / 3 : ℂ) ^ 3 * (Real.pi : ℂ) ^ 12) * (E₄ τ ^ 3 - E₆ τ ^ 2) = 0 := by
      linear_combination hzero
    have hconst : (4 / 3 : ℂ) ^ 3 * (Real.pi : ℂ) ^ 12 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero _ hπ)
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq, (mul_eq_zero.mp heq).resolve_left hconst,
      zero_div]
  · rw [standardPeriods_g₂, standardPeriods_g₃]
    linear_combination ((8 / 27 : ℂ) ^ 2 * (Real.pi : ℂ) ^ 12) * hτ

private theorem regular_y {a b x y : ℂ} (h : a ^ 3 - 27 * b ^ 2 ≠ 0)
    (hxy : y ^ 2 = 4 * x ^ 3 - a * x - b) (hy : y = 0) :
    12 * x ^ 2 - a ≠ 0 := by
  intro hbad
  have ha : a = 12 * x ^ 2 := (sub_eq_zero.mp hbad).symm
  have hb : b = -8 * x ^ 3 := by
    rw [hy, ha] at hxy
    linear_combination hxy
  exact h (by rw [ha, hb]; ring)

private theorem wp_hasDerivAt (M : PeriodPair) {z : ℂ} (hz : z ∉ M.lattice) :
    HasDerivAt M.weierstrassP (M.derivWeierstrassP z) z := by
  rw [← M.deriv_weierstrassP]
  exact (M.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt

private theorem wp_prime_hasDerivAt (M : PeriodPair) {z : ℂ} (hz : z ∉ M.lattice) :
    HasDerivAt M.derivWeierstrassP (6 * M.weierstrassP z ^ 2 - M.g₂ / 2) z := by
  have hfin : ∀ w, meromorphicOrderAt M.derivWeierstrassP w ≠ ⊤ := by
    apply M.meromorphic_derivWeierstrassP.exists_meromorphicOrderAt_ne_top_iff_forall.mp
    refine ⟨0, ?_⟩
    rw [← M.deriv_weierstrassP, meromorphicOrderAt_deriv_eq_sub_one (n := -2) (by norm_num)
      (M.order_weierstrassP 0 (zero_mem _))]
    simp
  have heq : ∀ w ∉ M.lattice,
      M.derivWeierstrassP w * (deriv M.derivWeierstrassP w - (6 * M.weierstrassP w ^ 2 - M.g₂ / 2)) = 0 := by
    intro w hw
    have hY := (M.analyticOnNhd_derivWeierstrassP w hw).differentiableAt.hasDerivAt
    have hX := wp_hasDerivAt M hw
    have hev : (fun t => M.derivWeierstrassP t ^ 2) =ᶠ[𝓝 w]
        (fun t => 4 * M.weierstrassP t ^ 3 - M.g₂ * M.weierstrassP t - M.g₃) := by
      filter_upwards [M.isClosed_lattice.isOpen_compl.mem_nhds hw] with t ht
      exact M.derivWeierstrassP_sq t ht
    have hd := ((hY.pow 2).congr_of_eventuallyEq hev.symm).unique
      ((((hX.pow 3).const_mul 4).sub (hX.const_mul M.g₂)).sub_const M.g₃)
    linear_combination hd / 2
  have hA := M.analyticOnNhd_derivWeierstrassP z hz
  have hX := M.analyticOnNhd_weierstrassP z hz
  have hC : ContinuousAt
      (fun t => deriv M.derivWeierstrassP t - (6 * M.weierstrassP t ^ 2 - M.g₂ / 2)) z :=
    hA.deriv.continuousAt.sub ((hX.continuousAt.pow 2).const_mul 6 |>.sub continuousAt_const)
  have hE : (fun t => deriv M.derivWeierstrassP t - (6 * M.weierstrassP t ^ 2 - M.g₂ / 2))
      =ᶠ[𝓝[≠] z] (0 : ℂ → ℂ) := by
    filter_upwards [nhdsWithin_le_nhds (M.isClosed_lattice.isOpen_compl.mem_nhds hz),
      (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (M.meromorphic_derivWeierstrassP z)).mp (hfin z)]
      with w hw hY
    exact (mul_eq_zero.mp (heq w hw)).resolve_left hY
  have h0 := ((hC.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).1 hE).eq_of_nhds
  change deriv M.derivWeierstrassP z - _ = 0 at h0
  rw [← sub_eq_zero.mp h0]
  exact hA.differentiableAt.hasDerivAt

private theorem wp_attains (M : PeriodPair) (x : ℂ) :
    ∃ z : ℂ, z ∉ M.lattice ∧ M.weierstrassP z = x := by
  classical
  by_contra! hn
  -- An omitted value would give an entire bounded periodic reciprocal.
  let f (z : ℂ) := if z ∈ M.lattice then 0 else (M.weierstrassP z - x)⁻¹
  have hA (z : ℂ) : AnalyticAt ℂ f z := by
    by_cases hz : z ∈ M.lattice
    · apply AnalyticAt.of_meromorphicOrderAt_pos _ (by simp [f, hz])
      have hE : f =ᶠ[𝓝[≠] z] (fun w => (M.weierstrassP w + (-x))⁻¹) := by
        filter_upwards [nhdsWithin_le_nhds (M.compl_lattice_sdiff_singleton_mem_nhds z),
          self_mem_nhdsWithin] with w hw hw'
        have hwl : w ∉ M.lattice := fun hl => hw ⟨hl, hw'⟩
        simp [f, hwl, sub_eq_add_neg]
      rw [meromorphicOrderAt_congr hE]
      change 0 < meromorphicOrderAt ((M.weierstrassP + fun _ : ℂ => -x)⁻¹) z
      rw [meromorphicOrderAt_inv]
      have hlt : meromorphicOrderAt M.weierstrassP z < meromorphicOrderAt (fun _ : ℂ => -x) z := by
        rw [M.order_weierstrassP z hz]
        exact (WithTop.coe_lt_coe.mpr (by decide : (-2 : ℤ) < 0)).trans_le
          analyticAt_const.meromorphicOrderAt_nonneg
      change 0 < -meromorphicOrderAt (M.weierstrassP + (fun _ : ℂ => -x)) z
      rw [meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const (-x) z) hlt,
        M.order_weierstrassP z hz]
      norm_num
    · refine (((M.analyticOnNhd_weierstrassP z hz).sub analyticAt_const).inv
        (sub_ne_zero.mpr (hn z hz))).congr ?_
      filter_upwards [M.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
      change w ∉ M.lattice at hw
      simp [f, hw]
  have hper (z w : ℂ) (hw : w ∈ M.lattice) : f (z + w) = f z := by
    have hwl : z + w ∈ M.lattice ↔ z ∈ M.lattice :=
      M.lattice.toAddSubgroup.add_mem_cancel_right hw
    simp only [f, hwl, M.weierstrassP_add_coe z ⟨w, hw⟩]
  have hd : Differentiable ℂ f := fun z => (hA z).differentiableAt
  have hconstant := hd.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic M.lattice f hd.continuous hper).isBounded
    (M.ω₁ / 2) 0
  exact (inv_ne_zero (sub_ne_zero.mpr (hn _ M.ω₁_div_two_notMem_lattice)))
    (by simpa [f, M.ω₁_div_two_notMem_lattice] using hconstant)

private theorem wp_pair_attains (M : PeriodPair) (x y : ℂ)
    (hxy : y ^ 2 = 4 * x ^ 3 - M.g₂ * x - M.g₃) :
    ∃ z : ℂ, z ∉ M.lattice ∧ (M.weierstrassP z, M.derivWeierstrassP z) = (x, y) := by
  obtain ⟨z, hz, hx⟩ := wp_attains M x
  have hs := M.derivWeierstrassP_sq z hz
  rw [hx, ← hxy] at hs
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with hy | hy
  · exact ⟨z, hz, by simp [hx, hy]⟩
  · exact ⟨-z, by simpa using hz, by simp [M.weierstrassP_neg, M.derivWeierstrassP_neg, hx, hy]⟩

private theorem lattice_subset_loop_periods (M : PeriodPair)
    (h : M.g₂ ^ 3 - 27 * M.g₃ ^ 2 ≠ 0) :
    (M.lattice : Set ℂ) ⊆ Set.range (fun γ : AffineLoop M.g₂ M.g₃ => γ.period 1) := by
  classical
  intro l hl
  obtain ⟨w, hw⟩ : ∃ w : ℂ, ∀ t : ℝ, w + (t : ℂ) * l ∉ M.lattice := by
    by_cases hl0 : l = 0
    · exact ⟨M.ω₁ / 2, fun t => by simpa [hl0] using M.ω₁_div_two_notMem_lattice⟩
    · letI : Countable M.lattice := (M.latticeEquivProd.toEquiv.countable_iff).2 inferInstance
      obtain ⟨r, hr⟩ := (Set.countable_range (fun z : M.lattice => ((z : ℂ) / l).im)).dense_compl (𝕜 := ℝ) |>.nonempty
      refine ⟨(r : ℂ) * Complex.I * l, fun t ht => hr ?_⟩
      refine ⟨⟨_, ht⟩, ?_⟩
      change (((r : ℂ) * Complex.I * l + (t : ℂ) * l) / l).im = r
      rw [← add_mul, mul_div_cancel_right₀ _ hl0]
      simp [Complex.mul_im, Complex.add_im]
  let q (t : ℝ) := w + (t : ℂ) * l
  have hq (t : ℝ) : HasDerivAt q l t := by
    simpa [q, Complex.ofRealCLM_apply] using
      ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const l).const_add w
  have hqs : ContDiff ℝ 1 q := by
    exact contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
  let P (z : ℂ) := (M.weierstrassP z, M.derivWeierstrassP z)
  have hP (t : ℝ) : ContDiffAt ℝ 1 P (q t) := by
    apply ContDiffAt.restrict_scalars (𝕜 := ℝ) (𝕜' := ℂ)
    exact ((M.analyticOnNhd_weierstrassP _ (hw t)).prod
      (M.analyticOnNhd_derivWeierstrassP _ (hw t))).contDiffAt
  have hclosed : P (q 0) = P (q 1) := by
    simp only [P, q, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, add_zero, one_mul,
      M.weierstrassP_add_coe w ⟨l, hl⟩, M.derivWeierstrassP_add_coe w ⟨l, hl⟩]
  let γ : AffineLoop M.g₂ M.g₃ :=
    ⟨P ∘ q, contDiff_iff_contDiffAt.mpr (fun t => (hP t).comp t hqs.contDiffAt),
      hclosed, fun t _ => M.derivWeierstrassP_sq _ (hw t)⟩
  refine ⟨γ, ?_⟩
  unfold AffineLoop.period
  calc
    _ = ∫ _t : ℝ in (0 : ℝ)..1, l := by
      apply intervalIntegral.integral_congr
      intro t _
      have hX := ((wp_hasDerivAt M (hw t)).scomp t (hq t)).deriv
      have hY := ((wp_prime_hasDerivAt M (hw t)).scomp t (hq t)).deriv
      change 1 * (if M.derivWeierstrassP (q t) = 0 then
        2 * deriv (fun s : ℝ => M.derivWeierstrassP (q s)) t /
          (12 * M.weierstrassP (q t) ^ 2 - M.g₂)
        else deriv (fun s : ℝ => M.weierstrassP (q s)) t / M.derivWeierstrassP (q t)) = l
      simp only [Function.comp_def] at hX hY
      change deriv (fun s : ℝ => M.weierstrassP (q s)) t =
        l • M.derivWeierstrassP (q t) at hX
      change deriv (fun s : ℝ => M.derivWeierstrassP (q s)) t =
        l • (6 * M.weierstrassP (q t) ^ 2 - M.g₂ / 2) at hY
      rw [one_mul, hX, hY, smul_eq_mul, smul_eq_mul]
      split_ifs with hy
      · have hn := regular_y h (M.derivWeierstrassP_sq _ (hw t)) hy
        apply (div_eq_iff hn).2
        ring
      · exact mul_div_cancel_right₀ _ hy
    _ = l := by simp

private noncomputable def curveRate {a b : ℂ} (γ : AffineLoop a b) (t : ℝ) : ℂ :=
  if (γ.toFun t).2 = 0 then
    2 * deriv (fun s : ℝ => (γ.toFun s).2) t / (12 * (γ.toFun t).1 ^ 2 - a)
  else
    deriv (fun s : ℝ => (γ.toFun s).1) t / (γ.toFun t).2

private noncomputable def curveVector (a : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.2, 6 * p.1 ^ 2 - a / 2)

private theorem curveODE {a b : ℂ} (γ : AffineLoop a b) (h : a ^ 3 - 27 * b ^ 2 ≠ 0) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt γ.toFun (curveRate γ t • curveVector a (γ.toFun t)) t := by
  let X := fun s : ℝ => (γ.toFun s).1
  let Y := fun s : ℝ => (γ.toFun s).2
  have hX := (γ.smooth.fst.differentiable (by decide) t).hasDerivAt
  have hY := (γ.smooth.snd.differentiable (by decide) t).hasDerivAt
  change HasDerivAt X (deriv X t) t at hX
  change HasDerivAt Y (deriv Y t) t at hY
  have hd := ((hY.pow 2).hasDerivWithinAt.congr_of_mem
    (s := Icc (0 : ℝ) 1) (f₁ := fun s => 4 * X s ^ 3 - a * X s - b)
    (fun s hs => (γ.onCurve s hs).symm) ht).derivWithin (uniqueDiffOn_Icc_zero_one t ht)
  have hd' := ((((hX.pow 3).const_mul 4).sub (hX.const_mul a)).sub_const b).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc_zero_one t ht)
  change derivWithin (fun s => 4 * X s ^ 3 - a * X s - b) (Icc (0 : ℝ) 1) t = _ at hd'
  rw [hd] at hd'
  have he : 2 * Y t * deriv Y t = (12 * X t ^ 2 - a) * deriv X t := by
    norm_num at hd'
    linear_combination hd'
  have he' : deriv X t = curveRate γ t * Y t ∧
      deriv Y t = curveRate γ t * (6 * X t ^ 2 - a / 2) := by
    change deriv X t = (if Y t = 0 then 2 * deriv Y t / (12 * X t ^ 2 - a)
      else deriv X t / Y t) * Y t ∧ deriv Y t =
      (if Y t = 0 then 2 * deriv Y t / (12 * X t ^ 2 - a) else deriv X t / Y t) *
        (6 * X t ^ 2 - a / 2)
    split_ifs with hy
    · have hn := regular_y (a := a) (b := b) (x := X t) (y := Y t)
          h (γ.onCurve t ht) hy
      simp only [hy, mul_zero, zero_mul] at he ⊢
      refine ⟨(mul_eq_zero.mp he.symm).resolve_left hn, ?_⟩
      field_simp [hn]
      ring
    · refine ⟨(div_mul_cancel₀ _ hy).symm, ?_⟩
      field_simp
      linear_combination he
  change HasDerivAt (fun s => (X s, Y s))
    (curveRate γ t * Y t, curveRate γ t * (6 * X t ^ 2 - a / 2)) t
  rw [← he'.1, ← he'.2]
  exact hX.prodMk hY

private theorem curveRate_continuousOn {a b : ℂ} (γ : AffineLoop a b)
    (h : a ^ 3 - 27 * b ^ 2 ≠ 0) : ContinuousOn (curveRate γ) (Icc (0 : ℝ) 1) := by
  intro t ht
  let X := fun s : ℝ => (γ.toFun s).1
  let Y := fun s : ℝ => (γ.toFun s).2
  have hx : Continuous X := γ.smooth.continuous.fst
  have hy : Continuous Y := γ.smooth.continuous.snd
  have hdx : Continuous (deriv X) := γ.smooth.fst.continuous_deriv_one
  have hdy : Continuous (deriv Y) := γ.smooth.snd.continuous_deriv_one
  by_cases hY : Y t = 0
  · have hn := regular_y h (γ.onCurve t ht) hY
    have hd : Continuous (fun s => 12 * X s ^ 2 - a) :=
      ((hx.pow 2).const_mul 12).sub continuous_const
    refine (((hdy.const_mul 2).continuousAt.div hd.continuousAt hn).continuousWithinAt).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (hd.continuousAt.eventually_ne hn), self_mem_nhdsWithin]
        with s hs hst
      have hXY := ((γ.smooth.fst.differentiable (by decide) s).hasDerivAt).prodMk
        (γ.smooth.snd.differentiable (by decide) s).hasDerivAt
      have he := congrArg Prod.snd (hXY.unique (curveODE γ h s hst))
      change deriv Y s = curveRate γ s * (6 * X s ^ 2 - a / 2) at he
      apply (eq_div_iff hs).2
      linear_combination -2 * he
    · simp [curveRate, show (γ.toFun t).2 = 0 from hY, X, Y]
  · refine ((hdx.continuousAt.div hy.continuousAt hY).continuousWithinAt).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (hy.continuousAt.eventually_ne hY)] with s hs
      simp [curveRate, show (γ.toFun s).2 ≠ 0 from hs, X, Y]
    · simp [curveRate, show (γ.toFun t).2 ≠ 0 from hY, X, Y]

private theorem curveODE_unique (a : ℂ) (f g : ℝ → ℂ × ℂ) (r : ℝ → ℂ) (t₀ : ℝ)
    (hr : ContinuousAt r t₀) (hf : ContinuousAt f t₀) (hg : ContinuousAt g t₀)
    (hf' : ∀ᶠ t in 𝓝 t₀, HasDerivAt f (r t • curveVector a (f t)) t)
    (hg' : ∀ᶠ t in 𝓝 t₀, HasDerivAt g (r t • curveVector a (g t)) t)
    (he : f t₀ = g t₀) : f =ᶠ[𝓝 t₀] g := by
  have hV : ContDiffAt ℝ 1 (curveVector a) (f t₀) := by unfold curveVector; fun_prop
  obtain ⟨K, s, hs, hKl⟩ := hV.exists_lipschitzOnWith
  let R : NNReal := ‖r t₀‖₊ + 1
  have hR : ∀ᶠ t in 𝓝 t₀, ‖r t‖ < (R : ℝ) := by
    apply (hr.norm.eventually_lt continuousAt_const)
    simp [R]
  apply ODE_solution_unique_of_eventually (K := R * K) (s := fun _ => s)
    (v := fun t p => r t • curveVector a p) ?_
    (hf'.and (hf hs)) (hg'.and (hg (he ▸ hs))) he
  filter_upwards [hR] with t ht
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  rw [dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_mul, mul_assoc]
  exact mul_le_mul ht.le (by simpa only [dist_eq_norm] using hKl.dist_le_mul p hp q hq)
    (norm_nonneg _) R.coe_nonneg

private noncomputable def wpPair (M : PeriodPair) (z : ℂ) : ℂ × ℂ :=
  (M.weierstrassP z, M.derivWeierstrassP z)

private theorem wpPair_continuousAt (M : PeriodPair) {z : ℂ} (hz : z ∉ M.lattice) :
    ContinuousAt (wpPair M) z :=
  ((M.analyticOnNhd_weierstrassP z hz).prod
    (M.analyticOnNhd_derivWeierstrassP z hz)).continuousAt

private theorem wpPair_ODE (M : PeriodPair) (q : ℝ → ℂ) {t : ℝ} {r : ℂ}
    (hq : HasDerivAt q r t) (ht : q t ∉ M.lattice) :
    HasDerivAt (wpPair M ∘ q) (r • curveVector M.g₂ (wpPair M (q t))) t :=
  ((wp_hasDerivAt M ht).scomp t hq).prodMk ((wp_prime_hasDerivAt M ht).scomp t hq)

private theorem wpPair_fiber (M : PeriodPair) {v w : ℂ} (hv : v ∉ M.lattice)
    (hw : w ∉ M.lattice) (he : wpPair M v = wpPair M w) : v - w ∈ M.lattice := by
  let q (u : ℂ) (t : ℝ) := (t : ℂ) + u
  have hq (u : ℂ) (t : ℝ) : HasDerivAt (q u) 1 t := by
    simpa [q] using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const u
  have h0 (u : ℂ) : q u 0 = u := by simp [q]
  have hC (u : ℂ) (hu : u ∉ M.lattice) : ContinuousAt (wpPair M ∘ q u) 0 := by
    exact (wpPair_continuousAt M (show q u 0 ∉ M.lattice by rwa [h0])).comp
      (hq u 0).continuousAt
  have hD (u : ℂ) (hu : u ∉ M.lattice) :
      ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (wpPair M ∘ q u)
        ((1 : ℂ) • curveVector M.g₂ ((wpPair M ∘ q u) t)) t := by
    filter_upwards [((hq u 0).continuousAt.preimage_mem_nhds
      (M.isClosed_lattice.isOpen_compl.mem_nhds (show q u 0 ∉ M.lattice by rwa [h0])))] with t ht
    exact wpPair_ODE M (q u) (hq u t) ht
  have hE := curveODE_unique M.g₂ (wpPair M ∘ q v) (wpPair M ∘ q w) (fun _ => 1) 0
    continuousAt_const (hC v hv) (hC w hw) (hD v hv) (hD w hw)
    (by simpa only [Function.comp_apply, h0] using he)
  -- ODE uniqueness gives equality on a real interval, and meromorphic continuation
  -- then identifies the poles of the two translates.
  let X (u : ℂ) (z : ℂ) := M.weierstrassP (z + u)
  have hA (u : ℂ) (hu : u ∉ M.lattice) : AnalyticAt ℂ (X u) 0 := by
    have h := M.analyticOnNhd_weierstrassP (0 + u) (by simpa using hu)
    have hAffine : AnalyticAt ℂ (fun z : ℂ => z + u) 0 := analyticAt_id.add analyticAt_const
    exact h.comp (f := fun z : ℂ => z + u) (x := 0) hAffine
  have hto : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto Complex.ofReal (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt
      rw [Complex.ofReal_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  have hF : ∃ᶠ z in 𝓝[≠] (0 : ℂ), X v z = X w z := by
    apply hto.frequently
    apply Eventually.frequently
    exact (hE.filter_mono nhdsWithin_le_nhds).mono (fun t ht => congrArg Prod.fst ht)
  have hLoc := ((hA v hv).frequently_eq_iff_eventually_eq (hA w hw)).mp hF
  let D : ℂ → ℂ := X v - X w
  have hMer (u : ℂ) : Meromorphic (X u) :=
    fun z => meromorphicAt_comp_add_const_iff_meromorphicAt.mpr (M.meromorphic_weierstrassP (z + u))
  have htop : meromorphicOrderAt D 0 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [hLoc.filter_mono nhdsWithin_le_nhds] with z hz
    exact sub_eq_zero.mpr hz
  have htop' : meromorphicOrderAt D (-w) = ⊤ := by
    by_contra hn
    exact (((hMer v).sub (hMer w)).exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨-w, hn⟩) 0 htop
  have hEq : X v =ᶠ[𝓝[≠] (-w)] X w :=
    (meromorphicOrderAt_eq_top_iff.mp htop').mono fun z hz => sub_eq_zero.mp hz
  have hOrders := meromorphicOrderAt_congr hEq
  change meromorphicOrderAt (M.weierstrassP ∘ (· + v)) (-w) =
    meromorphicOrderAt (M.weierstrassP ∘ (· + w)) (-w) at hOrders
  rw [meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt,
    meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, neg_add_cancel,
    M.order_weierstrassP 0 (zero_mem _), ← sub_eq_neg_add] at hOrders
  by_contra hn
  have hnon := (M.analyticOnNhd_weierstrassP (v - w) hn).meromorphicOrderAt_nonneg
  rw [hOrders] at hnon
  exact (not_le_of_gt (WithTop.coe_lt_coe.mpr (by decide : (-2 : ℤ) < 0))) hnon

private theorem wpPair_matching_closed (M : PeriodPair) {q : ℝ → ℂ} {f : ℝ → ℂ × ℂ}
    (hq : Continuous q) (hf : Continuous f) :
    IsClosed {t | q t ∉ M.lattice ∧ wpPair M (q t) = f t} := by
  let s := {t | q t ∉ M.lattice ∧ wpPair M (q t) = f t}
  change IsClosed s
  refine isClosed_of_closure_subset ?_
  intro t ht
  haveI : NeBot (𝓝[s] t) := mem_closure_iff_nhdsWithin_neBot.mp ht
  have hE : wpPair M ∘ q =ᶠ[𝓝[s] t] f := by
    filter_upwards [self_mem_nhdsWithin (s := s) (a := t)] with u hu
    exact hu.2
  have hn : q t ∉ M.lattice := by
    intro hp
    have hT : Tendsto q (𝓝[s] t) (𝓝[≠] q t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hq.continuousAt.continuousWithinAt, ?_⟩
      filter_upwards [self_mem_nhdsWithin (s := s) (a := t)] with u hu
      intro heq
      exact hu.1 ((mem_singleton_iff.mp heq).symm ▸ hp)
    have hP := tendsto_cobounded_of_meromorphicOrderAt_neg
      (show meromorphicOrderAt M.weierstrassP (q t) < 0 by
        rw [M.order_weierstrassP _ hp]
        exact WithTop.coe_lt_coe.mpr (by decide : (-2 : ℤ) < 0))
    have hB : Tendsto (fun u => (f u).1) (𝓝[s] t) (Bornology.cobounded ℂ) :=
      (hP.comp hT).congr' (hE.mono fun _ heq => congrArg Prod.fst heq)
    have hN : Tendsto (fun u => (f u).1) (𝓝[s] t) (𝓝 (f t).1) :=
      hf.fst.continuousAt.continuousWithinAt
    have hbot := hB.inf hN
    rw [inf_idem, (Metric.disjoint_cobounded_nhds _).eq_bot, tendsto_bot_right_iff] at hbot
    exact (‹NeBot (𝓝[s] t)›.ne hbot)
  exact ⟨hn, tendsto_nhds_unique_of_eventuallyEq
    ((wpPair_continuousAt M hn).comp hq.continuousAt).continuousWithinAt
    hf.continuousAt.continuousWithinAt hE⟩

private theorem loop_period_mem_lattice (M : PeriodPair)
    (h : M.g₂ ^ 3 - 27 * M.g₃ ^ 2 ≠ 0) (γ : AffineLoop M.g₂ M.g₃) :
    γ.period 1 ∈ M.lattice := by
  let t₀ : ℝ := 1 / 2
  have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 := by norm_num [t₀]
  obtain ⟨z₀, hz₀, hinit⟩ := wp_pair_attains M (γ.toFun t₀).1 (γ.toFun t₀).2
    (γ.onCurve t₀ (Ioo_subset_Icc_self ht₀))
  let r (t : ℝ) := curveRate γ (projIcc 0 1 zero_le_one t)
  have hr : Continuous r :=
    (continuousOn_iff_continuous_restrict.mp (curveRate_continuousOn γ h)).comp continuous_projIcc
  have hr_eq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : r t = curveRate γ t := by
    simp only [r, projIcc_of_mem (zero_le_one : (0 : ℝ) ≤ 1) ht]
  -- Integrating the differential lifts the loop to the parameter plane.
  let q (t : ℝ) := z₀ + ∫ s in t₀..t, r s
  have hq_deriv (t : ℝ) : HasDerivAt q (r t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable _ _)
      hr.aestronglyMeasurable.stronglyMeasurableAtFilter hr.continuousAt).const_add _
  have hq : Continuous q := continuous_iff_continuousAt.mpr fun t => (hq_deriv t).continuousAt
  have hq₀ : q t₀ = z₀ := by simp [q]
  let s := {t | q t ∉ M.lattice ∧ wpPair M (q t) = γ.toFun t}
  have hs : IsClosed s := wpPair_matching_closed M hq γ.smooth.continuous
  have hs₀ : t₀ ∈ s := by
    change q t₀ ∉ M.lattice ∧ wpPair M (q t₀) = γ.toFun t₀
    rw [hq₀]
    exact ⟨hz₀, hinit⟩
  have hopen : IsOpen (Ioo (0 : ℝ) 1 ∩ s) := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hI := isOpen_Ioo.mem_nhds ht.1
    have hOff := hq.continuousAt.preimage_mem_nhds
      (M.isClosed_lattice.isOpen_compl.mem_nhds ht.2.1)
    have hEq : wpPair M ∘ q =ᶠ[𝓝 t] γ.toFun := by
      apply curveODE_unique M.g₂ _ _ r t hr.continuousAt
        ((wpPair_continuousAt M ht.2.1).comp hq.continuousAt) γ.smooth.continuous.continuousAt
      · filter_upwards [hOff] with u hu
        exact wpPair_ODE M q (hq_deriv u) hu
      · filter_upwards [hI] with u hu
        rw [hr_eq u (Ioo_subset_Icc_self hu)]
        exact curveODE γ h u (Ioo_subset_Icc_self hu)
      · exact ht.2.2
    filter_upwards [hI, hOff, hEq] with u hu hoff heq
    exact ⟨hu, hoff, heq⟩
  have hsub : Ioo (0 : ℝ) 1 ⊆ s := by
    apply (isPreconnected_Ioo.subset_of_closure_inter_subset hopen
      ⟨t₀, ht₀, ht₀, hs₀⟩ ?_).trans inter_subset_right
    intro t ht
    exact ⟨ht.2, (closure_minimal inter_subset_right hs) ht.1⟩
  have hsub' : Icc (0 : ℝ) 1 ⊆ s := by
    rw [← closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact closure_minimal hsub hs
  have h0 := hsub' (left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
  have h1 := hsub' (right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
  have hlat : q 1 - q 0 ∈ M.lattice :=
    wpPair_fiber M h1.1 h0.1 (h1.2.trans (γ.closed.symm.trans h0.2.symm))
  have he : q 1 - q 0 = γ.period 1 := by
    simp only [q, add_sub_add_left_eq_sub, AffineLoop.period, one_mul]
    rw [intervalIntegral.integral_interval_sub_left (hr.intervalIntegrable _ _)
      (hr.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact hr_eq t ht
  rwa [he] at hlat

private theorem lattice_eq_loop_periods (M : PeriodPair)
    (h : M.g₂ ^ 3 - 27 * M.g₃ ^ 2 ≠ 0) :
    (M.lattice : Set ℂ) = Set.range (fun γ : AffineLoop M.g₂ M.g₃ => γ.period 1) := by
  refine Set.Subset.antisymm (lattice_subset_loop_periods M h) ?_
  rintro _ ⟨γ, rfl⟩
  exact loop_period_mem_lattice M h γ

private theorem period_mul (a b : ℂ) (γ : AffineLoop a b) (c : ℂ) :
    γ.period c = c * γ.period 1 := by
  simp only [AffineLoop.period, one_mul, intervalIntegral.integral_const_mul]

theorem OMA.solution : type_of% @OMA.S_mo_338171.main := by
  intro K _ _ σ a b c hab hc L hL
  have hab' : (σ a) ^ 3 - 27 * (σ b) ^ 2 ≠ 0 := by
    simpa only [map_sub, map_pow, map_mul, map_ofNat] using
      ((map_ne_zero σ).2 hab)
  have hc' : σ c ≠ 0 := (map_ne_zero σ).2 hc
  obtain ⟨M, h₂, h₃⟩ := exists_lattice_invariants (σ a) (σ b) hab'
  have hM := lattice_eq_loop_periods M (by simpa only [h₂, h₃] using hab')
  rw [h₂, h₃] at hM
  have hscale : (L.lattice : Set ℂ) = (fun z : ℂ => σ c * z) '' (M.lattice : Set ℂ) := by
    rw [hL, hM, ← Set.range_comp']
    exact congrArg Set.range (funext fun γ => period_mul _ _ γ _)
  refine ⟨⟨a / c ^ 4, ?_⟩, ⟨b / c ^ 6, ?_⟩⟩
  · simp only [map_div₀, map_pow, PeriodPair.g₂] at h₂ ⊢
    rw [lattice_G_mul M L hc' hscale, ← h₂, div_eq_mul_inv]
    ring
  · simp only [map_div₀, map_pow, PeriodPair.g₃] at h₃ ⊢
    rw [lattice_G_mul M L hc' hscale, ← h₃, div_eq_mul_inv]
    ring
