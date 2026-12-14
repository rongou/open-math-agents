import OMAStatements.S_mo_430060

namespace OMA.S_mo_430060

private lemma exp_eq_one_eq_zero {u : ℝ} (h : Real.exp u = 1) : u = 0 :=
  Real.exp_injective (h.trans Real.exp_zero.symm)

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (ha : 0 ≤ f a)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Icc a b, 0 ≤ f' x) : 0 ≤ f b := by
  by_contra hlt
  push Not at hlt
  let ε : ℝ := (-f b) / (2 * (b - a) + 1)
  have hε : 0 < ε := by
    dsimp only [ε]
    have hden : 0 < 2 * (b - a) + 1 := by linarith
    exact div_pos (by linarith) hden
  let g : ℝ → ℝ := fun x => f x + ε * (x - a)
  have hgd : ∀ x ∈ Set.Icc a b, HasDerivAt g (f' x + ε) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => ε * (y - a)) ε x := by
      have h := ((hasDerivAt_id x).sub (hasDerivAt_const x a)).const_mul ε
      exact h.congr_deriv (by ring)
    exact (hd x hx).add h1
  have hcont : ContinuousOn g (Set.Icc a b) :=
    fun x hx => (hgd x hx).continuousAt.continuousWithinAt
  obtain ⟨m, hm_mem, hm_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) hcont
  have hma : m = a := by
    by_contra hne
    have ham : a < m := lt_of_le_of_ne hm_mem.1 (Ne.symm hne)
    have hderiv_pos : 0 < f' m + ε := by linarith [hpos m hm_mem]
    have hslope := hasDerivAt_iff_tendsto_slope.mp (hgd m hm_mem)
    have hev1 : ∀ᶠ y in nhdsWithin m {m}ᶜ, 0 < slope g m y :=
      hslope.eventually (isOpen_Ioi.mem_nhds hderiv_pos)
    have hev2 : ∀ᶠ y in nhdsWithin m {m}ᶜ, a < y :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ham)
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hev1.and hev2))
    let y : ℝ := m - min (δ / 2) ((m - a) / 2)
    have hstep_pos : 0 < min (δ / 2) ((m - a) / 2) :=
      lt_min (half_pos hδ) (half_pos (by linarith))
    have hstep_lt_δ : min (δ / 2) ((m - a) / 2) < δ :=
      lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hstep_lt_ma : min (δ / 2) ((m - a) / 2) < m - a :=
      lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hdist : dist y m < δ := by
      rw [Real.dist_eq]
      have : y - m = -min (δ / 2) ((m - a) / 2) := by dsimp only [y]; ring
      rw [this, abs_neg, abs_of_pos hstep_pos]
      exact hstep_lt_δ
    have hyne : y ≠ m := by dsimp only [y]; linarith
    have ⟨hsl, hya⟩ := hδ_ball hdist hyne
    rw [slope_def_field] at hsl
    have hy_sub : y - m < 0 := by dsimp only [y]; linarith
    have hnum : g y - g m < 0 :=
      (div_pos_iff.mp hsl).resolve_left (fun h => by linarith [h.2]) |>.1
    have hy_mem : y ∈ Set.Icc a b := ⟨le_of_lt hya, le_trans (le_of_lt (by linarith)) hm_mem.2⟩
    have hle : g m ≤ g y := hm_min hy_mem
    linarith
  have hgb : g a ≤ g b := by
    rw [← hma]
    exact hm_min ⟨hab, le_rfl⟩
  have hga : g a = f a := by dsimp only [g]; ring
  have hgb_def : g b = f b + ε * (b - a) := rfl
  have hbound : ε * (b - a) < -f b := by
    dsimp only [ε]
    have hden : 0 < 2 * (b - a) + 1 := by linarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith
  linarith

private lemma exp_quad_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    1 + u + u ^ 2 / 2 ≤ Real.exp u ∧ Real.exp u ≤ 1 + u + u ^ 2 / 2 + u ^ 3 := by
  have hexp_le_two : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), Real.exp x ≤ 2 := by
    intro x hx
    have h1 : 1 - x ≤ Real.exp (-x) := by
      have := Real.add_one_le_exp (-x)
      linarith
    have hpos : 0 < 1 - x := by linarith [hx.2]
    have hmul : (1 - x) * Real.exp x ≤ 1 := by
      calc
        (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos x))
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hhalf : (1 / 2 : ℝ) ≤ 1 - x := by linarith [hx.2]
    have h2 : (1 / 2 : ℝ) * Real.exp x ≤ 1 := by
      calc
        (1 / 2 : ℝ) * Real.exp x ≤ (1 - x) * Real.exp x :=
          mul_le_mul_of_nonneg_right hhalf (le_of_lt (Real.exp_pos x))
        _ ≤ 1 := hmul
    linarith
  have hge1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.exp x - 1 := by
    intro x hx
    have := Real.add_one_le_exp x
    linarith
  have hsq_d : ∀ y : ℝ, HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
    intro y
    have hfun : (fun z : ℝ => z ^ 2) = fun z => z * z := funext (fun z => sq z)
    rw [hfun]
    exact ((hasDerivAt_id y).mul (hasDerivAt_id y)).congr_deriv (by dsimp only [id]; ring)
  have hcube_d : ∀ y : ℝ, HasDerivAt (fun z : ℝ => z ^ 3) (3 * y ^ 2) y := by
    intro y
    have hfun : (fun z : ℝ => z ^ 3) = fun z => z ^ 2 * z := funext (fun z => pow_succ z 2)
    rw [hfun]
    exact ((hsq_d y).mul (hasDerivAt_id y)).congr_deriv (by dsimp only [id]; ring)
  have hge2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.exp x - 1 - x := by
    intro x hx
    exact nonneg_of_hasDerivAt_nonneg (f := fun z => Real.exp z - 1 - z)
      (f' := fun z => Real.exp z - 1) hx (by simp)
      (fun y _ => (((Real.hasDerivAt_exp y).sub (hasDerivAt_const y (1 : ℝ))).sub
        (hasDerivAt_id y)).congr_deriv (by ring))
      (fun y hy => hge1 y hy.1)
  have hlow : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    have h := nonneg_of_hasDerivAt_nonneg (f := fun x => Real.exp x - 1 - x - x ^ 2 / 2)
      (f' := fun x => Real.exp x - 1 - x) hu0 (by simp)
      (fun y _ => by
        have h1 := ((Real.hasDerivAt_exp y).sub (hasDerivAt_const y (1 : ℝ))).sub (hasDerivAt_id y)
        have h2 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) y y :=
          ((hsq_d y).div_const 2).congr_deriv (by ring)
        exact (h1.sub h2).congr_deriv (by ring))
      (fun y hy => hge2 y hy.1)
    linarith
  have hup2 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ 1 + 6 * x - Real.exp x := by
    intro x hx
    exact nonneg_of_hasDerivAt_nonneg (f := fun z => 1 + 6 * z - Real.exp z)
      (f' := fun z => 6 - Real.exp z) hx.1 (by simp)
      (fun y _ => (((hasDerivAt_const y (1 : ℝ)).add ((hasDerivAt_id y).const_mul 6)).sub
        (Real.hasDerivAt_exp y)).congr_deriv (by ring))
      (fun y hy => by linarith [hexp_le_two y ⟨hy.1, le_trans hy.2 hx.2⟩])
  have hup1 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ 1 + x + 3 * x ^ 2 - Real.exp x := by
    intro x hx
    exact nonneg_of_hasDerivAt_nonneg (f := fun z => 1 + z + 3 * z ^ 2 - Real.exp z)
      (f' := fun z => 1 + 6 * z - Real.exp z) hx.1 (by simp)
      (fun y _ => by
        have h1 := (hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)
        have h2 : HasDerivAt (fun z : ℝ => 3 * z ^ 2) (6 * y) y :=
          ((hsq_d y).const_mul 3).congr_deriv (by ring)
        exact ((h1.add h2).sub (Real.hasDerivAt_exp y)).congr_deriv (by ring))
      (fun y hy => hup2 y ⟨hy.1, le_trans hy.2 hx.2⟩)
  have hup : Real.exp u ≤ 1 + u + u ^ 2 / 2 + u ^ 3 := by
    have h := nonneg_of_hasDerivAt_nonneg (f := fun x => 1 + x + x ^ 2 / 2 + x ^ 3 - Real.exp x)
      (f' := fun x => 1 + x + 3 * x ^ 2 - Real.exp x) hu0 (by simp)
      (fun y _ => by
        have h1 := (hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)
        have h2 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) y y :=
          ((hsq_d y).div_const 2).congr_deriv (by ring)
        exact (((h1.add h2).add (hcube_d y)).sub (Real.hasDerivAt_exp y)).congr_deriv (by ring))
      (fun y hy => hup1 y ⟨hy.1, le_trans hy.2 hu1⟩)
    linarith
  exact ⟨hlow, hup⟩

private lemma todd_properties :
    (∀ t : ℝ, t ≠ 0 → toddFunc t - toddFunc (-t) = t) ∧
    Filter.Tendsto toddFunc (nhdsWithin 0 {0}ᶜ) (nhds 1) ∧
    Filter.Tendsto (fun t : ℝ => (toddFunc t - 1) / t)
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / 2 : ℝ)) := by
  have hfunc : ∀ t : ℝ, t ≠ 0 → toddFunc t - toddFunc (-t) = t := by
    intro t ht
    unfold toddFunc
    rw [neg_neg]
    have h1 : 1 - Real.exp (-t) ≠ 0 := by
      intro h
      have : Real.exp (-t) = 1 := by linarith
      have : -t = 0 := exp_eq_one_eq_zero this
      exact ht (by linarith)
    have h2 : 1 - Real.exp t ≠ 0 := by
      intro h
      have : Real.exp t = 1 := by linarith
      exact ht (exp_eq_one_eq_zero this)
    have hrel : 1 - Real.exp t = -(Real.exp t * (1 - Real.exp (-t))) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      ring
    have hexp_mul : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hrel]
    field_simp [h1, ne_of_gt (Real.exp_pos t)]
    nlinarith [hexp_mul]
  have hden_lim : Filter.Tendsto (fun t : ℝ => (1 - Real.exp (-t)) / t)
      (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have hd : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
      have h := (Real.hasDerivAt_exp (-(0 : ℝ))).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      refine h.congr_deriv ?_
      simp
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
    have hneg := hslope.neg
    rw [neg_neg] at hneg
    refine hneg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    simp only [Real.exp_zero, neg_zero, zero_add, smul_eq_mul]
    field_simp [ht0]
    ring
  have htodd_lim : Filter.Tendsto toddFunc (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have hinv : Filter.Tendsto (fun t : ℝ => ((1 - Real.exp (-t)) / t)⁻¹)
        (nhdsWithin 0 {0}ᶜ) (nhds (1 : ℝ)⁻¹) := hden_lim.inv₀ (by norm_num)
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    unfold toddFunc
    rw [inv_div]
  have hnum_lim : Filter.Tendsto (fun t : ℝ => (Real.exp (-t) - 1 + t) / t ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / 2 : ℝ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hball : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, |t| < min (1 / 2 : ℝ) ε := by
      have hopen : IsOpen {t : ℝ | |t| < min (1 / 2 : ℝ) ε} :=
        isOpen_lt continuous_abs continuous_const
      have h0 : (0 : ℝ) ∈ {t : ℝ | |t| < min (1 / 2 : ℝ) ε} := by
        simp [hε]
      exact nhdsWithin_le_nhds (hopen.mem_nhds h0)
    filter_upwards [hball, self_mem_nhdsWithin] with t ht hne
    have ht_half : |t| < 1 / 2 := lt_of_lt_of_le ht (min_le_left _ _)
    have ht_eps : |t| < ε := lt_of_lt_of_le ht (min_le_right _ _)
    rw [Real.dist_eq]
    have hbound : |(Real.exp (-t) - 1 + t) / t ^ 2 - 1 / 2| ≤ |t| := by
      rcases lt_or_gt_of_ne hne with ht_neg | ht_pos
      · set u : ℝ := -t
        have hu0 : 0 ≤ u := by linarith
        have hu_pos : 0 < u := by linarith
        have hu1 : u ≤ 1 / 2 := by
          have := (abs_lt.mp ht_half).1
          linarith
        have ⟨hlow, hup⟩ := exp_quad_bounds hu0 hu1
        have hdiff : (Real.exp (-t) - 1 + t) / t ^ 2 - 1 / 2 =
            (Real.exp u - (1 + u + u ^ 2 / 2)) / u ^ 2 := by
          have ht_ne : t ≠ 0 := ne_of_lt ht_neg
          dsimp only [u]
          field_simp [ht_ne]
          ring
        rw [hdiff, abs_of_nonneg (div_nonneg (by linarith) (sq_nonneg u)),
          abs_of_neg ht_neg]
        have hle : (Real.exp u - (1 + u + u ^ 2 / 2)) / u ^ 2 ≤ u := by
          rw [div_le_iff₀ (sq_pos_of_pos hu_pos)]
          nlinarith
        exact hle
      · have ht0 : 0 ≤ t := le_of_lt ht_pos
        have ht1 : t ≤ 1 / 2 := le_of_lt (abs_lt.mp ht_half).2
        have ⟨hlow, hup⟩ := exp_quad_bounds ht0 ht1
        have hexp_ge1 : 1 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
        have hexp_pos : 0 < Real.exp t := Real.exp_pos t
        have hpos_coef : 0 < 1 - t + t ^ 2 / 2 := by nlinarith
        have hmul_lo : 1 ≤ (1 - t + t ^ 2 / 2) * Real.exp t := by
          have h1 : (1 - t + t ^ 2 / 2) * (1 + t + t ^ 2 / 2) ≤
              (1 - t + t ^ 2 / 2) * Real.exp t :=
            mul_le_mul_of_nonneg_left hlow (le_of_lt hpos_coef)
          nlinarith [sq_nonneg (t ^ 2)]
        have hmul_hi : (1 - t + t ^ 2 / 2) * Real.exp t ≤ 1 + t ^ 3 := by
          have h1 : (1 - t + t ^ 2 / 2) * Real.exp t ≤
              (1 - t + t ^ 2 / 2) * (1 + t + t ^ 2 / 2 + t ^ 3) :=
            mul_le_mul_of_nonneg_left hup (le_of_lt hpos_coef)
          have hpoly : (1 - t + t ^ 2 / 2) * (1 + t + t ^ 2 / 2 + t ^ 3) =
              1 + t ^ 3 - t ^ 4 * (3 / 4 - t / 2) := by ring
          have hrem : 0 ≤ t ^ 4 * (3 / 4 - t / 2) := by
            have : 0 ≤ 3 / 4 - t / 2 := by linarith
            positivity
          linarith
        have hident : (Real.exp (-t) - 1 + t) / t ^ 2 - 1 / 2 =
            (1 - (1 - t + t ^ 2 / 2) * Real.exp t) / (t ^ 2 * Real.exp t) := by
          have hexp_mul : Real.exp (-t) * Real.exp t = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          field_simp [ne_of_gt ht_pos, ne_of_gt hexp_pos]
          nlinarith [hexp_mul]
        rw [hident, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos ht_pos) hexp_pos),
          abs_of_pos ht_pos]
        have habs_num : |1 - (1 - t + t ^ 2 / 2) * Real.exp t| ≤ t ^ 3 := by
          rw [abs_le]
          constructor <;> linarith
        rw [div_le_iff₀ (mul_pos (sq_pos_of_pos ht_pos) hexp_pos)]
        have hge : t ^ 3 ≤ t * (t ^ 2 * Real.exp t) := by
          have : t * (t ^ 2 * Real.exp t) = t ^ 3 * Real.exp t := by ring
          rw [this]
          nlinarith [pow_nonneg ht0 3]
        linarith
    exact lt_of_le_of_lt hbound ht_eps
  have hbernoulli : Filter.Tendsto (fun t : ℝ => (toddFunc t - 1) / t)
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / 2 : ℝ)) := by
    have hq := hnum_lim.div hden_lim (by norm_num)
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    simp only [Pi.div_apply]
    unfold toddFunc
    have h1 : 1 - Real.exp (-t) ≠ 0 := by
      intro h
      have : Real.exp (-t) = 1 := by linarith
      have : -t = 0 := exp_eq_one_eq_zero this
      exact ht0 (by linarith)
    field_simp [ht0, h1]
    ring
  exact ⟨hfunc, htodd_lim, hbernoulli⟩

private lemma exp_vandermonde_det (n : ℕ) (x : Fin n → ℝ) :
    (Matrix.of (fun i j : Fin n => Real.exp (x i) ^ (n - 1 - j.val))).det =
      Real.exp (∑ i : Fin n, weylRho n i * x i) * weylDenom x := by
  let v : Fin n → ℝ := fun i => Real.exp (x (Fin.rev i))
  have hsub : Matrix.of (fun i j : Fin n => Real.exp (x i) ^ (n - 1 - j.val)) =
      (Matrix.vandermonde v).submatrix Fin.rev Fin.rev := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.vandermonde, v, Fin.rev_rev,
      Fin.val_rev]
    congr 1
    omega
  have hdet_eq : (Matrix.of (fun i j : Fin n => Real.exp (x i) ^ (n - 1 - j.val))).det =
      (Matrix.vandermonde v).det := by
    rw [hsub]
    let e : Equiv.Perm (Fin n) := Equiv.ofBijective Fin.rev
      ⟨Fin.rev_injective, Fin.rev_surjective⟩
    have he : (e : Fin n → Fin n) = Fin.rev := rfl
    have hsplit : (Matrix.vandermonde v).submatrix Fin.rev Fin.rev =
        ((Matrix.vandermonde v).submatrix e id).submatrix id e := rfl
    rw [hsplit, Matrix.det_permute', Matrix.det_permute]
    have hsign : ((Equiv.Perm.sign e : ℤ) : ℝ) * ((Equiv.Perm.sign e : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> simp [h]
    calc
      (Equiv.Perm.sign e : ℝ) * ((Equiv.Perm.sign e : ℝ) * (Matrix.vandermonde v).det)
        = (((Equiv.Perm.sign e : ℤ) : ℝ) * ((Equiv.Perm.sign e : ℤ) : ℝ)) *
            (Matrix.vandermonde v).det := by ring
      _ = (Matrix.vandermonde v).det := by rw [hsign, one_mul]
  rw [hdet_eq, Matrix.det_vandermonde]
  have hprod_rev :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i)) =
      ∏ a : Fin n, ∏ b ∈ Finset.Ioi a, (Real.exp (x a) - Real.exp (x b)) := by
    let P : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
    have h1 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i)) =
        ∏ p ∈ P, (v p.2 - v p.1) := by
      rw [Finset.prod_sigma' Finset.univ (fun i : Fin n => Finset.Ioi i) (fun i j => v j - v i)]
      refine Finset.prod_bij (fun (p : Σ _ : Fin n, Fin n) _ => (p.1, p.2))
        (fun p hp => by
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Finset.mem_Ioi.mp (Finset.mem_sigma.mp hp).2)
        (fun p₁ _ p₂ _ h => by
          cases p₁; cases p₂
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; rfl)
        (fun p hp => by
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr hp⟩, rfl⟩)
        (fun _ _ => rfl)
    have h2 : (∏ a : Fin n, ∏ b ∈ Finset.Ioi a, (Real.exp (x a) - Real.exp (x b))) =
        ∏ p ∈ P, (Real.exp (x p.1) - Real.exp (x p.2)) := by
      rw [Finset.prod_sigma' Finset.univ (fun a : Fin n => Finset.Ioi a)
        (fun a b => Real.exp (x a) - Real.exp (x b))]
      refine Finset.prod_bij (fun (p : Σ _ : Fin n, Fin n) _ => (p.1, p.2))
        (fun p hp => by
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Finset.mem_Ioi.mp (Finset.mem_sigma.mp hp).2)
        (fun p₁ _ p₂ _ h => by
          cases p₁; cases p₂
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; rfl)
        (fun p hp => by
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr hp⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [h1, h2]
    refine Finset.prod_bij (fun p _ => (Fin.rev p.2, Fin.rev p.1))
      (fun p hp => by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact Fin.rev_lt_rev.mpr hp)
      (fun p₁ _ p₂ _ h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Fin.rev_injective h.2) (Fin.rev_injective h.1))
      (fun p hp => by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(Fin.rev p.2, Fin.rev p.1), ?_, ?_⟩
        · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Fin.rev_lt_rev.mpr hp
        · simp)
      (fun p _ => by simp [v])
  rw [hprod_rev]
  have hfactor : ∀ a : Fin n, ∀ b ∈ Finset.Ioi a,
      Real.exp (x a) - Real.exp (x b) = Real.exp (x a) * (1 - Real.exp (-(x a - x b))) := by
    intro a b _
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  have hsplit : (∏ a : Fin n, ∏ b ∈ Finset.Ioi a, (Real.exp (x a) - Real.exp (x b))) =
      (∏ a : Fin n, ∏ _b ∈ Finset.Ioi a, Real.exp (x a)) * weylDenom x := by
    unfold weylDenom
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro a _
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro b hb
    exact hfactor a b hb
  rw [hsplit]
  congr 1
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl ?_
  intro a _
  rw [Finset.prod_const, Fin.card_Ioi]
  unfold weylRho
  rw [Real.exp_nat_mul]

private lemma weyl_denom_identity (n : ℕ) (x : Fin n → ℝ) :
    (∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℝ) * Real.exp (∑ i : Fin n, weylRho n i * x (σ i))) =
      Real.exp (∑ i : Fin n, weylRho n i * x i) * weylDenom x := by
  rw [← exp_vandermonde_det n x, Matrix.det_apply]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul]
  congr 1
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl ?_
  intro i _
  simp only [Matrix.of_apply, weylRho, Real.exp_nat_mul]

private lemma weyl_denom_perm (n : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    Real.exp (∑ i : Fin n, weylRho n i * x (σ i)) * weylDenom (x ∘ σ) =
      (Equiv.Perm.sign σ : ℝ) * (Real.exp (∑ i : Fin n, weylRho n i * x i) * weylDenom x) := by
  change Real.exp (∑ i : Fin n, weylRho n i * (x ∘ σ) i) * weylDenom (x ∘ σ) = _
  rw [← exp_vandermonde_det n (x ∘ σ), ← exp_vandermonde_det n x]
  have hsub : Matrix.of (fun i j : Fin n => Real.exp ((x ∘ σ) i) ^ (n - 1 - j.val)) =
      (Matrix.of (fun i j : Fin n => Real.exp (x i) ^ (n - 1 - j.val))).submatrix σ id := by
    ext i j
    rfl
  rw [hsub, Matrix.det_permute]

private lemma weyl_denom_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) :
    weylDenom x ≠ 0 := by
  unfold weylDenom
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro i _
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro j hj hzero
  have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
  have h1 : Real.exp (-(x i - x j)) = 1 := by linarith
  have h2 : -(x i - x j) = 0 := exp_eq_one_eq_zero h1
  exact hij (hx (by linarith))

private lemma todd_weyl_bridge :
    ∀ (n : ℕ) (μ x : Fin n → ℝ), Function.Injective x →
      (∀ σ : Equiv.Perm (Fin n),
        toddLocalizationTerm μ x σ =
          ((Equiv.Perm.sign σ : ℝ) *
            Real.exp (∑ i : Fin n, (μ i + weylRho n i) * x (σ i))) /
            (Real.exp (∑ i : Fin n, weylRho n i * x i) * weylDenom x)) ∧
      (∑ σ : Equiv.Perm (Fin n), toddLocalizationTerm μ x σ) = weylCharSum μ x := by
  intro n μ x hx
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      toddLocalizationTerm μ x σ =
        ((Equiv.Perm.sign σ : ℝ) *
          Real.exp (∑ i : Fin n, (μ i + weylRho n i) * x (σ i))) /
          (Real.exp (∑ i : Fin n, weylRho n i * x i) * weylDenom x) := by
    intro σ
    have hprod_eq :
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (toddFunc (x (σ i) - x (σ j)) / (x (σ i) - x (σ j)))) =
          (weylDenom (x ∘ σ))⁻¹ := by
      unfold weylDenom
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl ?_
      intro i _
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl ?_
      intro j hj
      have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
      have hne : x (σ i) - x (σ j) ≠ 0 := sub_ne_zero.mpr (fun h => hij (σ.injective (hx h)))
      unfold toddFunc
      simp only [Function.comp_apply]
      field_simp [hne]
    have hden_x_ne : weylDenom x ≠ 0 := weyl_denom_ne_zero hx
    have hden_s_ne : weylDenom (x ∘ σ) ≠ 0 := weyl_denom_ne_zero (hx.comp σ.injective)
    have hperm := weyl_denom_perm n x σ
    have hsign_sq : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have hsum_add : (∑ i : Fin n, (μ i + weylRho n i) * x (σ i)) =
        (∑ i : Fin n, μ i * x (σ i)) + (∑ i : Fin n, weylRho n i * x (σ i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    unfold toddLocalizationTerm
    rw [hprod_eq, hsum_add, Real.exp_add]
    have hden_ne : Real.exp (∑ i : Fin n, weylRho n i * x i) * weylDenom x ≠ 0 :=
      mul_ne_zero (ne_of_gt (Real.exp_pos _)) hden_x_ne
    rw [eq_div_iff hden_ne]
    calc
      Real.exp (∑ i : Fin n, μ i * x (σ i)) * (weylDenom (x ∘ σ))⁻¹ *
          (Real.exp (∑ i : Fin n, weylRho n i * x i) * weylDenom x)
        = Real.exp (∑ i : Fin n, μ i * x (σ i)) * (weylDenom (x ∘ σ))⁻¹ *
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (Real.exp (∑ i : Fin n, weylRho n i * x i) * weylDenom x)) := by
              rw [hsign_sq, one_mul]
      _ = Real.exp (∑ i : Fin n, μ i * x (σ i)) * (weylDenom (x ∘ σ))⁻¹ *
          ((Equiv.Perm.sign σ : ℝ) *
            (Real.exp (∑ i : Fin n, weylRho n i * x (σ i)) * weylDenom (x ∘ σ))) := by
              rw [mul_assoc ((Equiv.Perm.sign σ : ℤ) : ℝ), hperm]
      _ = (Equiv.Perm.sign σ : ℝ) *
          (Real.exp (∑ i : Fin n, μ i * x (σ i)) *
            Real.exp (∑ i : Fin n, weylRho n i * x (σ i))) := by
              field_simp [hden_s_ne]
  refine ⟨hterm, ?_⟩
  unfold weylCharSum
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [hterm σ, div_eq_mul_inv]

private lemma todd_genus_one :
    ∀ (n : ℕ) (x : Fin n → ℝ), Function.Injective x →
      (∑ σ : Equiv.Perm (Fin n), toddLocalizationTerm (fun _ => 0) x σ) = 1 := by
  intro n x hx
  rw [(todd_weyl_bridge n (fun _ => 0) x hx).2]
  unfold weylCharSum
  simp only [zero_add]
  rw [weyl_denom_identity n x]
  have hden_ne : Real.exp (∑ i : Fin n, weylRho n i * x i) * weylDenom x ≠ 0 :=
    mul_ne_zero (ne_of_gt (Real.exp_pos _)) (weyl_denom_ne_zero hx)
  exact div_self hden_ne

private lemma sl2_character_and_limit :
    ∀ (m : ℕ),
      (∀ a b : ℝ, a ≠ b →
        Real.exp ((m : ℝ) * a) * (toddFunc (a - b) / (a - b)) +
          Real.exp ((m : ℝ) * b) * (toddFunc (b - a) / (b - a)) =
          ∑ k ∈ Finset.range (m + 1),
            Real.exp ((k : ℝ) * a + ((m - k : ℕ) : ℝ) * b)) ∧
      Filter.Tendsto
        (fun t : ℝ => Real.exp ((m : ℝ) * t) * (toddFunc t / t) + toddFunc (-t) / (-t))
        (nhdsWithin 0 {0}ᶜ) (nhds ((m : ℝ) + 1)) := by
  have hchar : ∀ (m : ℕ) (a b : ℝ), a ≠ b →
      Real.exp ((m : ℝ) * a) * (toddFunc (a - b) / (a - b)) +
        Real.exp ((m : ℝ) * b) * (toddFunc (b - a) / (b - a)) =
        ∑ k ∈ Finset.range (m + 1),
          Real.exp ((k : ℝ) * a + ((m - k : ℕ) : ℝ) * b) := by
    intro m a b hab
    have hsub1 : a - b ≠ 0 := sub_ne_zero.mpr hab
    have hsub2 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    have h1 : 1 - Real.exp (-(a - b)) ≠ 0 := by
      intro h
      have : Real.exp (-(a - b)) = 1 := by linarith
      have : -(a - b) = 0 := exp_eq_one_eq_zero this
      exact hsub1 (by linarith)
    have h2 : 1 - Real.exp (-(b - a)) ≠ 0 := by
      intro h
      have : Real.exp (-(b - a)) = 1 := by linarith
      have : -(b - a) = 0 := exp_eq_one_eq_zero this
      exact hsub2 (by linarith)
    have ht1 : toddFunc (a - b) / (a - b) = (1 - Real.exp (-(a - b)))⁻¹ := by
      unfold toddFunc
      field_simp [hsub1, h1]
    have ht2 : toddFunc (b - a) / (b - a) = (1 - Real.exp (-(b - a)))⁻¹ := by
      unfold toddFunc
      field_simp [hsub2, h2]
    rw [ht1, ht2]
    have hrel : 1 - Real.exp (-(b - a)) = -(Real.exp (a - b) * (1 - Real.exp (-(a - b)))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      have harg : a - b + -(a - b) = 0 := by ring
      have harg2 : -(b - a) = a - b := by ring
      rw [harg, Real.exp_zero, harg2]
      ring
    induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, Real.exp_zero, one_mul, zero_add,
        Finset.range_one, Finset.sum_singleton, Nat.sub_zero, add_zero]
      rw [hrel]
      have hexp_mul : Real.exp (a - b) * Real.exp (-(a - b)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      field_simp [h1, ne_of_gt (Real.exp_pos (a - b))]
      nlinarith [hexp_mul]
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      have hshift :
          (∑ k ∈ Finset.range (m + 1),
            Real.exp ((k : ℝ) * a + ((m + 1 - k : ℕ) : ℝ) * b)) =
          Real.exp b * ∑ k ∈ Finset.range (m + 1),
            Real.exp ((k : ℝ) * a + ((m - k : ℕ) : ℝ) * b) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro k hk
        have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [← Real.exp_add]
        congr 1
        have hsub_eq : m + 1 - k = (m - k) + 1 := by omega
        rw [hsub_eq, Nat.cast_add, Nat.cast_one]
        ring
      rw [hshift, ← ih]
      have ha1 : Real.exp (((m + 1 : ℕ) : ℝ) * a) = Real.exp ((m : ℝ) * a) * Real.exp a := by
        rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]
        congr 1
        ring
      have hb1 : Real.exp (((m + 1 : ℕ) : ℝ) * b) = Real.exp b * Real.exp ((m : ℝ) * b) := by
        rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]
        congr 1
        ring
      have hexp_ab : Real.exp a * Real.exp (-(a - b)) = Real.exp b := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [ha1, hb1]
      field_simp [h1, h2]
      have hfact : Real.exp a - Real.exp b - Real.exp a * (1 - Real.exp (-(a - b))) = 0 := by
        linarith [hexp_ab]
      linear_combination Real.exp ((m : ℝ) * a) * (1 - Real.exp (-(b - a))) * hfact
  intro m
  refine ⟨hchar m, ?_⟩
  have hcont : Continuous (fun t : ℝ => ∑ k ∈ Finset.range (m + 1), Real.exp ((k : ℝ) * t)) :=
    continuous_finsetSum _ (fun k _ => Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hlim : Filter.Tendsto (fun t : ℝ => ∑ k ∈ Finset.range (m + 1), Real.exp ((k : ℝ) * t))
      (nhdsWithin 0 {0}ᶜ) (nhds ((m : ℝ) + 1)) := by
    have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have hval : (∑ k ∈ Finset.range (m + 1), Real.exp ((k : ℝ) * (0 : ℝ))) = (m : ℝ) + 1 := by
      simp
    rwa [hval] at h0
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h := hchar m t 0 ht
  simp only [sub_zero, zero_sub, mul_zero, Real.exp_zero, one_mul, add_zero] at h
  exact h.symm

end OMA.S_mo_430060

theorem OMA.solution : type_of% @OMA.S_mo_430060.main := by
  exact ⟨OMA.S_mo_430060.todd_properties,
    OMA.S_mo_430060.todd_weyl_bridge,
    OMA.S_mo_430060.weyl_denom_identity,
    OMA.S_mo_430060.todd_genus_one,
    OMA.S_mo_430060.sl2_character_and_limit⟩
