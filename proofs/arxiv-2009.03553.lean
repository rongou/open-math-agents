import OMAStatements.S_arxiv_2009_03553

open OMA.S_arxiv_2009_03553
open Filter Topology Polynomial
open scoped BigOperators

private theorem scaleDesc (c z : ℂ) (hz : z ≠ 0) (d : ℕ) :
    (descPochhammer ℤ d).smeval (c * z) * z⁻¹ ^ d =
      ∏ i ∈ Finset.range d, (c - (i : ℂ) * z⁻¹) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [descPochhammer_succ_right, smeval_mul, smeval_sub, smeval_X,
      smeval_natCast, pow_zero, nsmul_one, pow_succ, Finset.prod_range_succ, ← ih]
    have h : (c * z - (d : ℂ)) * z⁻¹ = c - (d : ℂ) * z⁻¹ := by
      field_simp
    rw [← h]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_03553.main := by
  intro k d ell hell
  let c : ℂ := -((k + 1 : ℕ) : ℂ) / ell
  have hi : Tendsto (fun m : ℝ => (m : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_zero] using
      (tendsto_ofReal_iff.mpr (tendsto_inv_atTop_zero (𝕜 := ℝ)))
  have hp : Tendsto (fun m : ℝ => ∏ i ∈ Finset.range d,
      (c - (i : ℂ) * (m : ℂ)⁻¹)) atTop (𝓝 (c ^ d)) := by
    have h := tendsto_finsetProd (f := fun (i : ℕ) (m : ℝ) =>
      c - (i : ℂ) * (m : ℂ)⁻¹) (a := fun _ => c) (Finset.range d) (by
      intro i _
      simpa using (tendsto_const_nhds (x := c)).sub
        (hi.const_mul (i : ℂ)))
    simpa using h
  have ht := (hp.const_mul ((d.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ d)).mul
    (hi.pow (k * d))
  have he : (fun m : ℝ =>
      (-1 : ℂ) ^ d * Ring.choose (-((k + 1 : ℕ) : ℂ) * (m : ℂ) / ell) d /
        (m : ℂ) ^ ((k + 1) * d)) =ᶠ[atTop]
      (fun m : ℝ => ((d.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ d) *
        (∏ i ∈ Finset.range d, (c - (i : ℂ) * (m : ℂ)⁻¹)) *
        (m : ℂ)⁻¹ ^ (k * d)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    have hz : (m : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hm
    rw [← scaleDesc c (m : ℂ) hz d]
    rw [show -((k + 1 : ℕ) : ℂ) * (m : ℂ) / ell = c * (m : ℂ) by
      dsimp [c]; ring]
    rw [Ring.choose_eq_smul, smul_eq_mul, Nat.add_mul, one_mul, pow_add]
    simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
    ring
  have hlim : ((d.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ d) * c ^ d *
      (0 : ℂ) ^ (k * d) =
      (if k = 0 then ell⁻¹ ^ d / (d.factorial : ℂ) else if d = 0 then 1 else 0) := by
    by_cases hk : k = 0
    · subst k
      simp [c, div_eq_mul_inv, ← mul_pow, mul_comm, mul_left_comm, mul_assoc]
    · by_cases hd : d = 0
      · subst d
        simp [hk]
      · simp [hk, hd, zero_pow (Nat.mul_ne_zero hk hd)]
  rw [← hlim]
  exact ht.congr' he.symm
