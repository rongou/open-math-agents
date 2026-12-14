import OMAStatements.S_arxiv_2403_06646

open Filter
open scoped Topology
open OMA.S_arxiv_2403_06646

-- adapted from `modes` in proofs/mo-123377.lean
private lemma eventually_det_ne_zero {n : ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hA : Tendsto A atTop (𝓝 L)) (hL : L.det ≠ 0) :
    ∀ᶠ k in atTop, (A k).det ≠ 0 :=
  (continuous_id.matrix_det.continuousAt.tendsto.comp hA).eventually_ne hL

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_06646.main := by
  intro N interior centers farthest hpos hlt hmax
  let d (i j : Fin N) := distanceSquared (centers i) (centers (farthest j))
  let q (i j : Fin N) := d i j / d i i
  let ν (k : ℕ) : ℝ := (k : ℝ) + 2
  -- Scale each row by the inverse of its farthest-distance power and Laplacian prefactor.
  let A (k : ℕ) : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j =>
    if interior i then
      q i j ^ (k + 1) * (Real.log (d i j) / 2 + (ν k)⁻¹)
    else
      q i j ^ (k + 2) * (Real.log (d i j) / 2)
  let L := Matrix.diagonal fun i => Real.log (d i i) / 2
  have hν : Tendsto (fun k => (ν k)⁻¹) atTop (𝓝 0) := by
    simpa only [ν, Nat.cast_add, Nat.cast_ofNat, Function.comp_def] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
  have hcoeff (i j : Fin N) :
      Tendsto (fun k => Real.log (d i j) / 2 + (ν k)⁻¹) atTop
        (𝓝 (Real.log (d i j) / 2)) := by
    simpa only [add_zero] using hν.const_add (Real.log (d i j) / 2)
  have hA : Tendsto A atTop (𝓝 L) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    by_cases hij : i = j
    · subst j
      have hq : q i i = 1 := div_self (hpos i).ne'
      cases hi : interior i
      · simpa only [A, L, hq, hi, Matrix.of_apply, Matrix.diagonal_apply_eq,
          Bool.false_eq_true, ↓reduceIte, one_pow, one_mul] using
          (tendsto_const_nhds (f := atTop) (x := Real.log (d i i) / 2))
      · simpa [A, L, hq, hi] using hcoeff i i
    · have hq₀ : 0 ≤ q i j := div_nonneg
        (add_nonneg (sq_nonneg _) (sq_nonneg _)) (hpos i).le
      have hq₁ : q i j < 1 := (div_lt_one (hpos i)).mpr
        (hmax i (farthest j) (fun h => hij (farthest.injective h).symm))
      have hp (s : ℕ) : Tendsto (fun k : ℕ => q i j ^ (k + s)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).comp (tendsto_add_atTop_nat s)
      cases hi : interior i
      · simpa [A, L, hi, hij] using (hp 2).mul_const (Real.log (d i j) / 2)
      · simpa [A, L, hi, hij] using (hp 1).mul (hcoeff i j)
  have hL : L.det ≠ 0 := by
    change (Matrix.diagonal fun i => Real.log (d i i) / 2).det ≠ 0
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      div_ne_zero (Real.log_neg (hpos i) (hlt i)).ne (by norm_num)
  filter_upwards [eventually_det_ne_zero hA hL] with k hk
  let scale (i : Fin N) : ℝ :=
    if interior i then 4 * ν k ^ 2 * d i i ^ (k + 1) else d i i ^ (k + 2)
  have hscale (i : Fin N) : scale i ≠ 0 := by
    have hd : 0 < d i i := hpos i
    have hνpos : 0 < ν k := by dsimp [ν]; positivity
    cases hi : interior i <;> simp only [scale, hi, Bool.false_eq_true, ↓reduceIte] <;> positivity
  have hscaled : (kansa interior centers k).submatrix id farthest =
      Matrix.of (fun i j => scale i * A k i j) := by
    ext i j
    have hpow (s : ℕ) : d i i ^ s * q i j ^ s = d i j ^ s := by
      rw [← mul_pow]
      congr 1
      exact mul_div_cancel₀ _ (hpos i).ne'
    cases hi : interior i
    · simp [kansa, scale, A, d, hi, hpow, ← mul_assoc]
    · simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, kansa, hi, ↓reduceIte,
        scale, A, ν]
      change 4 * ν k ^ 2 * d i j ^ (k + 1) * _ =
        (4 * ν k ^ 2 * d i i ^ (k + 1)) * (q i j ^ (k + 1) * _)
      rw [← hpow (k + 1)]
      ring
  intro hzero
  have hpermuted := Matrix.det_permute' farthest (kansa interior centers k)
  rw [hscaled, Matrix.det_mul_column, hzero, mul_zero] at hpermuted
  exact (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hscale i) hk) hpermuted
