import OMAStatements.S_mo_489870

-- Crux. For every natural prime p and every n,j : ℕ, the p-adic norm of
-- Δ_[1] ^[n] g j is at most ‖(p : ℚ_[p])‖ ^ (n / p), where for every l : ℕ,
-- g l = (-1)^l * (∏ i ∈ range l, ∏ r ∈ Ico 1 p, (p*i+r : ℕ))⁻¹ in ℚ_[p].

open OMA.S_mo_489870 Filter Finset Function IsUltrametricDist
open scoped Topology fwdDiff Polynomial Nat

local instance {p : ℕ} [Fact p.Prime] : IsBoundedSMul ℤ_[p] ℚ_[p] :=
  IsBoundedSMul.of_norm_smul_le fun a x ↦ by
    simp only [Algebra.smul_def, PadicInt.algebraMap_apply, norm_mul, PadicInt.norm_def, le_refl]

namespace DworkProof

variable {p : ℕ} [hp : Fact p.Prime]

private def block (p j : ℕ) : ℕ := ∏ r ∈ Ico 1 p, (p * j + r)

private def blocks (p l : ℕ) : ℕ := ∏ j ∈ range l, block p j

private noncomputable def g (p : ℕ) [Fact p.Prime] (l : ℕ) : ℚ_[p] :=
  (-1) ^ l * (blocks p l : ℚ_[p])⁻¹

private lemma block_norm (j : ℕ) : ‖(block p j : ℚ_[p])‖ = 1 := by
  unfold block
  rw [Nat.cast_prod, norm_prod]
  apply Finset.prod_eq_one
  intro r hr
  have hr' := Finset.mem_Ico.mp hr
  apply Padic.norm_natCast_eq_one_iff.mpr
  rw [hp.out.coprime_iff_not_dvd]
  intro h
  exact Nat.not_dvd_of_pos_of_lt (by omega) hr'.2
    ((Nat.dvd_add_iff_right (dvd_mul_right p j)).2 h)

private lemma blocks_norm (j : ℕ) : ‖(blocks p j : ℚ_[p])‖ = 1 := by
  unfold blocks
  rw [Nat.cast_prod, norm_prod]
  simp only [block_norm, Finset.prod_const_one]

private lemma block_nonzero (j : ℕ) : (block p j : ℚ_[p]) ≠ 0 := by
  intro h
  simpa [h] using block_norm (p := p) j

private lemma g_norm (j : ℕ) : ‖g p j‖ = 1 := by
  simp [g, norm_mul, norm_pow, norm_inv, blocks_norm]

private lemma g_step (j : ℕ) :
    (block p j : ℚ_[p]) * g p (j + 1) = -g p j := by
  unfold g blocks
  rw [prod_range_succ, Nat.cast_mul, pow_succ, mul_inv_rev]
  calc
    _ = ((block p j : ℚ_[p]) * (block p j : ℚ_[p])⁻¹) *
        ((-1 : ℚ_[p]) ^ j * -1 * ((∏ i ∈ range j, block p i : ℕ) : ℚ_[p])⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (block_nonzero j), one_mul]; ring

private lemma block_wilson (j : ℕ) : p ∣ block p j + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add, Nat.cast_one]
  have h : (block p j : ZMod p) = ((p - 1).factorial : ZMod p) := by
    unfold block
    rw [← prod_Ico_id_eq_factorial, Nat.sub_add_cancel (Nat.succ_le_of_lt hp.out.pos)]
    simp [Nat.cast_prod, Nat.cast_add, Nat.cast_mul]
  rw [h, ZMod.wilsons_lemma, neg_add_cancel]

private noncomputable def R (p : ℕ) [Fact p.Prime] (j : ℕ) : ℚ_[p] :=
  (block p j : ℚ_[p]) + 1

private lemma R_norm (j : ℕ) : ‖R p j‖ ≤ ‖(p : ℚ_[p])‖ := by
  obtain ⟨a, ha⟩ := block_wilson (p := p) j
  rw [R, ← Nat.cast_one, ← Nat.cast_add, ha, Nat.cast_mul, norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  simpa using Padic.norm_int_le_one (p := p) (a : ℤ)

private lemma diff_bound {f : ℕ → ℚ_[p]} {C : ℝ} (h : ∀ j, ‖f j‖ ≤ C) :
    ∀ n j, ‖Δ_[1] ^[n] f j‖ ≤ C := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    intro j
    rw [iterate_succ_apply', fwdDiff, sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans
      (max_le (ih (j + 1)) (by simpa only [norm_neg] using ih j))

private lemma diff_natCast (f : ℚ_[p] → ℚ_[p]) (n j : ℕ) :
    Δ_[1] ^[n] (fun i : ℕ ↦ f i) j = Δ_[1] ^[n] f (j : ℚ_[p]) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp only [iterate_succ_apply', fwdDiff, ih, Nat.cast_add, Nat.cast_one]

private lemma R_diff_zero {n : ℕ} (hn : p ≤ n) (j : ℕ) :
    Δ_[1] ^[n] (R p) j = 0 := by
  let Q : ℚ_[p][X] :=
    (∏ r ∈ Ico 1 p, (Polynomial.C (p : ℚ_[p]) * Polynomial.X + Polynomial.C (r : ℚ_[p]))) + 1
  have hQ : R p = fun i : ℕ ↦ Q.eval (i : ℚ_[p]) := by
    funext i
    simp [Q, R, block, Nat.cast_prod, Nat.cast_add, Nat.cast_mul, Polynomial.eval_prod]
  rw [hQ, diff_natCast Q.eval]
  have hdeg : Q.natDegree ≤ p - 1 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc
        _ ≤ ∑ _r ∈ Ico 1 p, (1 : ℕ) := by
          apply Finset.sum_le_sum
          intro r hr
          apply Polynomial.natDegree_add_le_of_degree_le
          · simpa only [pow_one] using
              Polynomial.natDegree_C_mul_X_pow_le (p : ℚ_[p]) 1
          · simp
        _ = p - 1 := by simp
    · simp
  have hpos := hp.out.pos
  rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := Q) (by omega)]
  rfl

private lemma diff_mul_bound (n : ℕ) (f h : ℕ → ℚ_[p]) (C : ℝ)
    (H : ∀ a b, a + b = n → ∀ x y, ‖Δ_[1] ^[a] f x‖ * ‖Δ_[1] ^[b] h y‖ ≤ C) :
    ∀ j, ‖Δ_[1] ^[n] (f * h) j‖ ≤ C := by
  induction n generalizing f h with
  | zero =>
    intro j
    simpa only [iterate_zero, id_eq, Pi.mul_apply, norm_mul] using H 0 0 rfl j j
  | succ n ih =>
    have heq : Δ_[1] (f * h) = Δ_[1] f * (fun j ↦ h (j + 1)) + f * Δ_[1] h := by
      funext j
      simp only [fwdDiff, Pi.mul_apply, Pi.add_apply]
      ring
    intro j
    rw [iterate_succ_apply, heq, fwdDiff_iter_add, Pi.add_apply]
    apply (norm_add_le_max _ _).trans
    apply max_le
    · apply ih
      intro a b hab x y
      rw [← iterate_succ_apply, fwdDiff_iter_comp_add]
      exact H (a + 1) b (by omega) x (y + 1)
    · apply ih
      intro a b hab x y
      rw [← iterate_succ_apply]
      exact H a (b + 1) (by omega) x y

-- Each nonzero difference of R has norm at most ‖p‖ and order at most p - 1.
private lemma g_diff_bound (n j : ℕ) :
    ‖Δ_[1] ^[n] (g p) j‖ ≤ ‖(p : ℚ_[p])‖ ^ (n / p) := by
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    cases n with
    | zero => simp [g_norm]
    | succ n =>
      have heq : Δ_[1] (g p) = R p * (fun i ↦ g p (i + 1)) := by
        funext i
        simp only [fwdDiff, Pi.mul_apply, R, add_mul, one_mul, g_step]
        abel
      rw [iterate_succ_apply, heq]
      apply diff_mul_bound
      intro a b hab x y
      by_cases ha : p ≤ a
      · rw [R_diff_zero ha, norm_zero, zero_mul]
        positivity
      · rw [fwdDiff_iter_comp_add]
        calc
          _ ≤ ‖(p : ℚ_[p])‖ * ‖(p : ℚ_[p])‖ ^ (b / p) :=
            mul_le_mul (diff_bound R_norm a x) (ih b (by omega) (y + 1))
              (norm_nonneg _) (norm_nonneg _)
          _ = ‖(p : ℚ_[p])‖ ^ (b / p + 1) := by rw [pow_succ']
          _ ≤ ‖(p : ℚ_[p])‖ ^ ((n + 1) / p) := by
            apply pow_le_pow_of_le_one (norm_nonneg _) (Padic.norm_p_lt_one (p := p)).le
            have hmul : (b / p + 2) * p = p * (b / p) + p + p := by ring
            suffices (n + 1) / p < b / p + 2 by omega
            apply (Nat.div_lt_iff_lt_mul hp.out.pos).mpr
            have hm := Nat.div_add_mod b p
            have hr := Nat.mod_lt b hp.out.pos
            omega

private lemma factorial_block (a : ℕ) :
    (a + p).factorial = a.factorial * (∏ r ∈ Ico 1 p, (a + r)) * (a + p) := by
  have h₁ : 1 ≤ a + 1 := by omega
  have h₂ : a + 1 ≤ a + p := by have := hp.out.pos; omega
  rw [← prod_Ico_id_eq_factorial, prod_Ico_succ_top (h₁.trans h₂)]
  rw [← prod_Ico_consecutive (fun i : ℕ ↦ i) h₁ h₂, prod_Ico_id_eq_factorial]
  rw [prod_Ico_add (fun i : ℕ ↦ i), Nat.add_comm 1 a, Nat.add_comm p a]

private lemma factorial_split (l : ℕ) :
    (p * l).factorial = p ^ l * l.factorial * blocks p l := by
  induction l with
  | zero => simp [blocks]
  | succ l ih =>
    have hb : blocks p (l + 1) = blocks p l * block p l := prod_range_succ _ _
    rw [Nat.mul_succ, factorial_block, ih, hb, pow_succ, Nat.factorial_succ]
    change p ^ l * l.factorial * blocks p l * block p l * (p * l + p) =
      p ^ l * p * ((l + 1) * l.factorial) * (blocks p l * block p l)
    ring

private lemma ratio_eq (l : ℕ) :
    (p : ℚ_[p]) ^ l * (l.factorial : ℚ_[p]) / ((p * l).factorial : ℚ_[p]) =
      (blocks p l : ℚ_[p])⁻¹ := by
  have h : (p : ℚ_[p]) ^ l * (l.factorial : ℚ_[p]) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))
      (Nat.cast_ne_zero.mpr l.factorial_ne_zero)
  rw [factorial_split, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, div_mul_eq_div_div,
    div_self h, one_div]

-- At x - 1, the Mahler series with these coefficients equals (g p x - g p 0) / x
-- for positive natural x.
private noncomputable def b (p : ℕ) [Fact p.Prime] (m : ℕ) : ℚ_[p] :=
  Δ_[1] ^[m + 1] (g p) 0 / ((m + 1 : ℕ) : ℚ_[p])

private lemma b_sign (m : ℕ) : (-1 : ℚ_[p]) ^ m * b p m = dworkTerm p m := by
  rw [b, ← mul_div_assoc, dworkTerm, fwdDiff_iter_eq_sum_shift, mul_sum, ← sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  have hle : l ≤ m + 1 := Nat.lt_succ_iff.mp (mem_range.mp hl)
  simp only [zero_add, nsmul_one, Nat.cast_id, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, ratio_eq, g]
  have hpow : (-1 : ℚ_[p]) ^ (m + 1 - l) * (-1 : ℚ_[p]) ^ l = (-1) ^ (m + 1) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hs : (-1 : ℚ_[p]) ^ m * (-1 : ℚ_[p]) ^ (m + 1) = -1 := by
    rw [← pow_add, show m + (m + 1) = 2 * m + 1 by omega, pow_add, pow_mul]
    norm_num
  calc
    _ = ((-1 : ℚ_[p]) ^ m * ((-1 : ℚ_[p]) ^ (m + 1 - l) * (-1 : ℚ_[p]) ^ l)) *
          (((m + 1).choose l : ℕ) : ℚ_[p]) * (blocks p l : ℚ_[p])⁻¹ := by ring
    _ = _ := by rw [hpow, hs]; ring

private lemma inv_norm_nat_le (n : ℕ) (hn : n ≠ 0) : ‖(n : ℚ_[p])‖⁻¹ ≤ (n : ℝ) := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn), Padic.valuation_natCast,
    zpow_neg, inv_inv, zpow_natCast]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (pow_padicValNat_dvd (p := p) (n := n))

private lemma b_tendsto : Tendsto (b p) atTop (𝓝 0) := by
  let q := ‖(p : ℚ_[p])‖
  have hq : q < 1 := Padic.norm_p_lt_one
  have hq₀ : 0 ≤ q := norm_nonneg _
  have hlim₁ := tendsto_self_mul_const_pow_of_lt_one hq₀ hq
  have hlim₂ := tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq
  have hlim : Tendsto (fun t : ℕ ↦ ((p : ℝ) * ((t : ℝ) + 1)) * q ^ t) atTop (𝓝 0) := by
    convert (hlim₁.add hlim₂).const_mul (p : ℝ) using 1
    · funext t
      ring
    · simp
  have hdiv : Tendsto (fun m : ℕ ↦ (m + 1) / p) atTop atTop :=
    (Nat.tendsto_div_const_atTop hp.out.ne_zero).comp
      (tendsto_atTop_mono (fun m : ℕ ↦ Nat.le_succ m) tendsto_id)
  refine squeeze_zero_norm (fun m ↦ ?_) (hlim.comp hdiv)
  have hm : m + 1 ≤ p * ((m + 1) / p + 1) := by
    have hmod := Nat.mod_lt (m + 1) hp.out.pos
    have h := Nat.div_add_mod (m + 1) p
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [b, norm_div, div_eq_mul_inv]
  have hm' : ((m + 1 : ℕ) : ℝ) ≤ (p : ℝ) * (((m + 1) / p : ℕ) + 1) := by
    exact_mod_cast hm
  calc
    _ ≤ q ^ ((m + 1) / p) * ((m + 1 : ℕ) : ℝ) :=
      mul_le_mul (g_diff_bound (m + 1) 0) (inv_norm_nat_le _ (Nat.succ_ne_zero m))
        (inv_nonneg.mpr (norm_nonneg _)) (pow_nonneg hq₀ _)
    _ = ((m + 1 : ℕ) : ℝ) * q ^ ((m + 1) / p) := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hm' (pow_nonneg hq₀ _)

private lemma summable_dwork : Summable (dworkTerm p) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
  have h := (tendsto_zero_iff_norm_tendsto_zero.mp (b_tendsto (p := p)))
  convert h using 1
  funext m
  rw [← b_sign, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

open PadicInt

private lemma b_series_nat (n : ℕ) :
    mahlerSeries (b p) (n : ℤ_[p]) =
      (g p (n + 1) - g p 0) / ((n + 1 : ℕ) : ℚ_[p]) := by
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))).mpr
  rw [mul_comm, mahlerSeries_apply_nat b_tendsto le_rfl, mul_sum]
  have hn := shift_eq_sum_fwdDiff_iter (1 : ℕ) (g p) (n + 1) 0
  simp only [zero_add, nsmul_one, Nat.cast_id] at hn
  rw [sum_range_succ'] at hn
  simp only [nsmul_eq_mul, Nat.choose_zero_right, Nat.cast_one, one_mul, iterate_zero, id_eq] at hn
  rw [← eq_sub_of_add_eq hn.symm]
  apply Finset.sum_congr rfl
  intro k hk
  have hchoose := congrArg (fun t : ℕ ↦ (t : ℚ_[p])) (Nat.add_one_mul_choose_eq n k)
  simp only [Nat.cast_mul] at hchoose
  rw [nsmul_eq_mul, ← mul_assoc, hchoose, b]
  have hk₀ : ((k + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [mul_assoc, mul_div_cancel₀ _ hk₀]

private lemma mahler_at_neg_one (m : ℕ) :
    mahler m (-1 : ℤ_[p]) = (-1 : ℤ_[p]) ^ m := by
  rw [mahler_apply, Ring.choose_neg, show (1 : ℤ_[p]) + (m : ℤ_[p]) - 1 = m by ring,
    Ring.choose_natCast, Nat.choose_self, Nat.cast_one, Units.smul_def, zsmul_eq_mul,
    mul_one, Int.cast_negOnePow_natCast]

private lemma b_series_neg_one :
    mahlerSeries (b p) (-1 : ℤ_[p]) = ∑' m, dworkTerm p m := by
  rw [mahlerSeries_apply b_tendsto]
  apply tsum_congr
  intro m
  rw [mahler_at_neg_one, ← b_sign, Algebra.smul_def, PadicInt.algebraMap_apply, PadicInt.coe_pow,
    PadicInt.coe_neg, PadicInt.coe_one]

private lemma gamma_inv {l : ℕ}
    (hl : (-1 : ℚ_[p]) ^ (p * l) = (-1 : ℚ_[p]) ^ l) :
    (gammaAtBlock p l)⁻¹ = -g p l := by
  change ((-1 : ℚ_[p]) ^ (1 + p * l) * (blocks p l : ℚ_[p]))⁻¹ = -g p l
  rw [mul_inv_rev, ← inv_pow, inv_neg, inv_one, pow_add, hl, pow_one, g]
  ring

private lemma gamma_sign (k : ℕ) (hk : 1 ≤ k) :
    (-1 : ℚ_[p]) ^ (p * p ^ k) = (-1 : ℚ_[p]) ^ (p ^ k) := by
  by_cases h : p = 2
  · have he : Even (p ^ k) := Nat.even_pow.mpr ⟨by simp [h], by omega⟩
    rw [he.neg_one_pow, (he.mul_left p).neg_one_pow]
  · rw [pow_mul, (hp.out.odd_of_ne_two h).neg_one_pow]

end DworkProof

open DworkProof PadicInt

theorem OMA.solution : type_of% @OMA.S_mo_489870.main := by
  intro p hp
  refine ⟨summable_dwork, ?_⟩
  have hpn : ‖(p : ℤ_[p])‖ < 1 := Padic.norm_p_lt_one
  have hx : Tendsto (fun k : ℕ ↦ (p : ℤ_[p]) ^ k - 1) atTop (𝓝 (-1)) := by
    simpa only [zero_sub] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hpn).sub_const 1
  have hf := ((mahlerSeries (b p)).continuous.tendsto (-1)).comp hx
  have hlim := hf.neg.div_const (p : ℚ_[p])
  rw [b_series_neg_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hkpos : 0 < p ^ k := pow_pos hp.out.pos _
  have hkadd : p ^ k - 1 + 1 = p ^ k := by omega
  have hkcast : ((p ^ k - 1 : ℕ) : ℤ_[p]) = (p : ℤ_[p]) ^ k - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
  have hs := b_series_nat (p := p) (p ^ k - 1)
  rw [hkcast, hkadd, Nat.cast_pow] at hs
  simp only [comp_apply, hs, gamma_inv (gamma_sign k hk), gamma_inv (by simp :
    (-1 : ℚ_[p]) ^ (p * 0) = (-1 : ℚ_[p]) ^ 0), pow_succ, div_mul_eq_div_div]
  ring
