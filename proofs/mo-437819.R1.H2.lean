import OMAReductions.R_mo_437819_R1

-- Step mo-437819.R1.H2 (proverK1q).
-- Everything below up to the final theorem is the merged parent proof proofs/mo-437819.lean
-- copied verbatim (credit to its authors), with its final theorem renamed from OMA.solution to
-- OMA.rootSolution_mo_437819. Reduction R1: reductions/mo-437819.R1.lean on main.

open Filter Asymptotics Set
open scoped Topology BigOperators fwdDiff NNReal


/-!
The approximation hypotheses force compatible jets for a formal quotient. The first
nonzero diagonal coefficient of the divisor is bounded away from zero on a ball of
directions. The convolution recurrence bounds the quotient jets there. Finite
differences of polynomials along lines transfer the bound to the unit ball.
-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem diag_eq_zero_of_bigO {f : E → ℝ} {p : FormalMultilinearSeries ℝ E ℝ}
    {n : ℕ} (hp : HasFPowerSeriesAt f p 0)
    (hf : f =O[𝓝 0] (fun y : E => ‖y‖ ^ (n + 1))) :
    ∀ k ≤ n, ∀ y : E, p k (fun _ => y) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hb : (fun y : E => ‖y‖ ^ (n + 1)) =O[𝓝 0] (fun y : E => ‖y‖ ^ (k + 1)) := by
      apply Asymptotics.IsBigOWith.isBigO (c := 1)
      rw [Asymptotics.isBigOWith_iff]
      have he : ∀ᶠ y : E in 𝓝 0, ‖y‖ < 1 := by
        filter_upwards [Metric.ball_mem_nhds (0 : E) zero_lt_one] with y hy
        simpa [Metric.mem_ball, dist_eq_norm] using hy
      filter_upwards [he] with y hy
      simpa only [one_mul, norm_pow, norm_norm] using
        pow_le_pow_of_le_one (norm_nonneg y) hy.le (Nat.succ_le_succ hk)
    have heq : p.partialSum (k + 1) = fun y => p k (fun _ => y) := by
      funext y
      apply Finset.sum_eq_single k
      · intro i hi hik
        exact ih i ((Finset.mem_range_succ_iff.mp hi).lt_of_ne hik)
          ((Finset.mem_range_succ_iff.mp hi).trans hk) y
      · intro h
        exact (h (Finset.mem_range_succ_iff.mpr le_rfl)).elim
    have hrem := hp.isBigO_sub_partialSum_pow (k + 1)
    rw [heq] at hrem
    have hdiag : (fun y : E => p k (fun _ => y)) =O[𝓝 0] (fun y : E => ‖y‖ ^ (k + 1)) := by
      simpa only [zero_add, sub_sub_cancel] using (hf.trans hb).sub hrem
    exact hdiag.continuousMultilinearMap_apply_eq_zero

open Polynomial

private noncomputable def linePolynomial {n : ℕ} (p : E [×n]→L[ℝ] ℝ) (v x : E) :
    Polynomial ℝ :=
  ∑ s : Finset (Fin n), monomial s.card (p (s.piecewise (fun _ => x) (fun _ => v)))

private theorem linePolynomial_eval {n : ℕ} (p : E [×n]→L[ℝ] ℝ) (v x : E) (t : ℝ) :
    (linePolynomial p v x).eval t = p (fun _ => v + t • x) := by
  classical
  rw [add_comm v (t • x)]
  change _ = p.toMultilinearMap ((fun _ => t • x) + (fun _ => v))
  rw [MultilinearMap.map_add_univ]
  simp only [linePolynomial, eval_finsetSum, eval_monomial]
  refine Finset.sum_congr rfl fun s _ => ?_
  have heq : s.piecewise (fun _ => t • x) (fun _ => v) =
      fun i => (if i ∈ s then t else 1) • s.piecewise (fun _ => x) (fun _ => v) i := by
    funext i
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
  rw [heq, MultilinearMap.map_smul_univ]
  simp [Finset.prod_ite_mem, mul_comm]

private theorem linePolynomial_natDegree {n : ℕ} (p : E [×n]→L[ℝ] ℝ) (v x : E) :
    (linePolynomial p v x).natDegree ≤ n := by
  classical
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [linePolynomial, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro s _
  rw [coeff_monomial, if_neg]
  exact ne_of_lt ((Finset.card_le_univ s |>.trans_eq (Fintype.card_fin n)).trans_lt hk)

private theorem linePolynomial_coeff {n : ℕ} (p : E [×n]→L[ℝ] ℝ) (v x : E) :
    (linePolynomial p v x).coeff n = p (fun _ => x) := by
  classical
  rw [linePolynomial, finsetSum_coeff, Finset.sum_eq_single Finset.univ]
  · simp
  · intro s _ hne
    rw [coeff_monomial, if_neg]
    exact ne_of_lt ((Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)).trans_eq (Finset.card_fin n))
  · simp

private theorem coeff_mul_factorial_le {n : ℕ} (p : Polynomial ℝ) (hp : p.natDegree ≤ n)
    {B : ℝ} (hb : ∀ i ≤ n, ‖p.eval (i : ℝ)‖ ≤ B) :
    ‖p.coeff n‖ * (n.factorial : ℝ) ≤ 2 ^ n * B := by
  have hdiff : Δ_[1] ^[n] p.eval (0 : ℝ) = p.coeff n * (n.factorial : ℝ) := by
    rcases hp.eq_or_lt with he | hl
    · subst n
      rw [Polynomial.fwdDiff_iter_degree_eq_factorial]
      rfl
    · simp [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hl, coeff_eq_zero_of_natDegree_lt hl]
  calc
    ‖p.coeff n‖ * (n.factorial : ℝ) = ‖Δ_[1] ^[n] p.eval (0 : ℝ)‖ := by
      rw [hdiff, norm_mul, Real.norm_natCast]
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B := by
      rw [fwdDiff_iter_eq_sum_shift]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [zsmul_eq_mul, norm_mul]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, norm_mul,
        norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_natCast, nsmul_one, zero_add]
      gcongr
      exact hb i (Finset.mem_range_succ_iff.mp hi)
    _ = 2 ^ n * B := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

private theorem diag_smul {n : ℕ} (p : E [×n]→L[ℝ] ℝ) (c : ℝ) (x : E) :
    p (fun _ => c • x) = c ^ n * p (fun _ => x) := by
  simpa using p.toMultilinearMap.map_smul_univ (fun _ => c) (fun _ => x)

/-- Extrapolate the top homogeneous coefficient from values on a ball of directions. -/
private theorem diag_bound_of_ball {n : ℕ} (p : E [×n]→L[ℝ] ℝ) (v : E)
    {δ B : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B)
    (hb : ∀ y, ‖y - v‖ < δ → ‖p (fun _ => y)‖ ≤ B)
    (x : E) (hx : ‖x‖ ≤ 1) :
    ‖p (fun _ => x)‖ ≤ B * Real.exp 1 * (2 * Real.exp 1 / δ) ^ n := by
  let s : ℝ := δ / (n + 1 : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  let P := linePolynomial p v (s • x)
  have hd := coeff_mul_factorial_le (B := B) P (linePolynomial_natDegree ..) (fun i hi => by
    rw [linePolynomial_eval, smul_smul]
    apply hb
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      (i : ℝ) * s * ‖x‖ ≤ (i : ℝ) * s := mul_le_of_le_one_right (by positivity) hx
      _ ≤ (n : ℝ) * s := by gcongr
      _ < δ := by dsimp [s]; rw [← mul_div_assoc]; apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr; nlinarith)
  rw [linePolynomial_coeff, diag_smul, norm_mul, Real.norm_eq_abs, abs_of_pos (pow_pos hs _)] at hd
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hscale : ‖p (fun _ => x)‖ ≤ 2 ^ n * B / (s ^ n * (n.factorial : ℝ)) := by
    apply (le_div_iff₀ (mul_pos (pow_pos hs _) hf)).mpr
    simpa only [mul_assoc, mul_left_comm] using hd
  have he := Real.pow_div_factorial_le_exp (x := (n : ℝ) + 1) (by positivity) n
  have hexp : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
    simp [← Real.exp_nsmul]
  rw [Real.exp_add, hexp] at he
  refine hscale.trans ?_
  calc
    2 ^ n * B / (s ^ n * (n.factorial : ℝ)) =
        B * (2 / δ) ^ n * (((n : ℝ) + 1) ^ n / (n.factorial : ℝ)) := by
      dsimp [s]
      rw [div_pow, div_pow]
      field_simp [hδ.ne', hf.ne']
    _ ≤ B * (2 / δ) ^ n * (Real.exp 1 ^ n * Real.exp 1) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = B * Real.exp 1 * (2 * Real.exp 1 / δ) ^ n := by
      rw [show 2 * Real.exp 1 / δ = (2 / δ) * Real.exp 1 by ring, mul_pow]
      ring

open ContinuousMultilinearMap

private noncomputable def mulTerm {i j : ℕ} (p : E [×i]→L[ℝ] ℝ) (q : E [×j]→L[ℝ] ℝ) :
    E [×(i+j)]→L[ℝ] ℝ :=
  domDomCongrₗᵢ ℝ E ℝ finSumFinEquiv
    ((currySumEquiv ℝ (Fin i) (Fin j) E ℝ).symm
      (((ContinuousLinearMap.id ℝ ℝ).smulRight q).compContinuousMultilinearMap p))

private theorem mulTerm_apply {i j : ℕ} (p : E [×i]→L[ℝ] ℝ) (q : E [×j]→L[ℝ] ℝ) (x : E) :
    mulTerm p q (fun _ => x) = p (fun _ => x) * q (fun _ => x) := rfl

private theorem norm_mulTerm_le {i j : ℕ} (p : E [×i]→L[ℝ] ℝ) (q : E [×j]→L[ℝ] ℝ) :
    ‖mulTerm p q‖ ≤ ‖p‖ * ‖q‖ := by
  rw [mulTerm, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  rw [mul_comm ‖p‖]
  gcongr
  exact ((ContinuousLinearMap.id ℝ ℝ).smulRight q).opNorm_le_bound (norm_nonneg q)
    (fun x => by simp [norm_smul, mul_comm])

open Finset.Nat

private noncomputable def mulSeries (p q : FormalMultilinearSeries ℝ E ℝ) :
    FormalMultilinearSeries ℝ E ℝ := fun n =>
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, if h : ij.1 + ij.2 = n then h ▸ mulTerm (p ij.1) (q ij.2) else 0

private theorem mulSeries_apply (p q : FormalMultilinearSeries ℝ E ℝ) (n : ℕ) (x : E) :
    mulSeries p q n (fun _ => x) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, p ij.1 (fun _ => x) * q ij.2 (fun _ => x) := by
  rw [mulSeries, sum_apply]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [dif_pos h]
  cases h
  exact mulTerm_apply _ _ _

private theorem mulSeries_norm_bound (p q : FormalMultilinearSeries ℝ E ℝ) (n : ℕ)
    (r : ℝ≥0) : ‖mulSeries p q n‖ * (r : ℝ) ^ n ≤
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (‖p ij.1‖ * (r : ℝ) ^ ij.1) * (‖q ij.2‖ * (r : ℝ) ^ ij.2) := by
  rw [mulSeries]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ij hij => ?_
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [dif_pos h]
  have hnorm : ‖(h ▸ mulTerm (p ij.1) (q ij.2) : E [×n]→L[ℝ] ℝ)‖ =
      ‖mulTerm (p ij.1) (q ij.2)‖ := by cases h; rfl
  rw [hnorm, ← h, pow_add]
  rw [mul_mul_mul_comm ‖p ij.1‖ ((r : ℝ) ^ ij.1)]
  exact mul_le_mul_of_nonneg_right (norm_mulTerm_le _ _) (by positivity)

private theorem hasFPowerSeriesAt_mul {f g : E → ℝ} {p q : FormalMultilinearSeries ℝ E ℝ}
    (hf : HasFPowerSeriesAt f p 0) (hg : HasFPowerSeriesAt g q 0) :
    HasFPowerSeriesAt (fun x => f x * g x) (mulSeries p q) 0 := by
  obtain ⟨rf, hf⟩ := hf
  obtain ⟨rg, hg⟩ := hg
  obtain ⟨r, hr, hlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_min hf.r_pos hg.r_pos)
  have hrf := (lt_min_iff.mp hlt).1
  have hrg := (lt_min_iff.mp hlt).2
  have hsum : Summable fun n => ‖mulSeries p q n‖ * (r : ℝ) ^ n :=
    (summable_sum_mul_antidiagonal_of_summable_mul
      (Summable.mul_of_nonneg (p.summable_norm_mul_pow (hrf.trans_le hf.r_le))
        (q.summable_norm_mul_pow (hrg.trans_le hg.r_le))
        (fun _ => by positivity) (fun _ => by positivity))).of_nonneg_of_le
          (fun _ => by positivity) (fun n => mulSeries_norm_bound p q n r)
  have hrad := (mulSeries p q).le_radius_of_summable hsum
  refine ⟨r, hrad, hr, ?_⟩
  intro x hx
  have hm := mem_eball_zero_iff.mp hx
  have hxp := mem_eball_zero_iff.mpr (hm.trans_le (hrf.le.trans hf.r_le))
  have hxq := mem_eball_zero_iff.mpr (hm.trans_le (hrg.le.trans hg.r_le))
  have hfp := (hf.hasSum (Metric.eball_subset_eball hrf.le hx)).tsum_eq
  have hgq := (hg.hasSum (Metric.eball_subset_eball hrg.le hx)).tsum_eq
  rw [← hfp, ← hgq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (p.summable_norm_apply hxp) (q.summable_norm_apply hxq)]
  simpa only [mulSeries_apply] using
    ((mulSeries p q).summable (mem_eball_zero_iff.mpr (hm.trans_le hrad))).hasSum

private theorem diag_mul_jet {f g h : E → ℝ} {p q t : FormalMultilinearSeries ℝ E ℝ}
    (hf : HasFPowerSeriesAt f p 0) (hg : HasFPowerSeriesAt g q 0)
    (hh : HasFPowerSeriesAt h t 0) {n : ℕ}
    (hO : (fun x => f x - h x * g x) =O[𝓝 0] (fun y : E => ‖y‖ ^ (n + 1))) :
    ∀ k ≤ n, ∀ x : E, p k (fun _ => x) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, t ij.1 (fun _ => x) * q ij.2 (fun _ => x) := by
  intro k hk x
  have hz := diag_eq_zero_of_bigO (hf.sub (hasFPowerSeriesAt_mul hh hg)) hO k hk x
  exact sub_eq_zero.mp (by simpa only [FormalMultilinearSeries.sub_apply,
    sub_apply, mulSeries_apply] using hz)

private theorem diag_bound {n : ℕ} (p : E [×n]→L[ℝ] ℝ) (x : E) :
    ‖p (fun _ => x)‖ ≤ ‖p‖ * ‖x‖ ^ n := by
  simpa using p.le_opNorm (fun _ => x)

private theorem diag_bound_of_unit_ball {n : ℕ} (p : E [×n]→L[ℝ] ℝ) {B : ℝ}
    (hb : ∀ x : E, ‖x‖ ≤ 1 → ‖p (fun _ => x)‖ ≤ B) (x : E) :
    ‖p (fun _ => x)‖ ≤ B * ‖x‖ ^ n := by
  by_cases hx : x = 0
  · subst x
    cases n with
    | zero => simpa using hb 0 (by simp)
    | succ n => simpa using diag_bound p (0 : E)
  · have hxnorm := norm_pos_iff.mpr hx
    let y := ‖x‖⁻¹ • x
    have hy : ‖y‖ = 1 := by
      simp [y, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹), hxnorm.ne']
    have hyx : ‖x‖ • y = x := by simp [y, smul_smul, hxnorm.ne']
    have he := diag_smul p ‖x‖ y
    rw [hyx] at he
    rw [he, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ n), mul_comm]
    exact mul_le_mul_of_nonneg_right (hb y hy.le) (by positivity)

private theorem diag_eq_of_ball {n : ℕ} (p q : E [×n]→L[ℝ] ℝ) (v : E)
    {δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ x, ‖x - v‖ < δ → p (fun _ => x) = q (fun _ => x)) (x : E) :
    p (fun _ => x) = q (fun _ => x) := by
  have he := diag_bound_of_unit_ball (p - q) (B := 0) (fun y hy => by
    simpa using diag_bound_of_ball (p - q) v hδ (B := 0) le_rfl (fun z hz => by
      simp [hb z hz]) y hy) x
  simpa [sub_eq_zero] using he

private theorem diag_continuous {n : ℕ} (p : E [×n]→L[ℝ] ℝ) :
    Continuous (fun x : E => p (fun _ => x)) :=
  p.cont.comp (continuous_pi fun _ => continuous_id)

private theorem antidiagonal_shift (a b : ℕ → ℝ) (d j : ℕ) (hb : ∀ i < d, b i = 0) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (d+j), a ij.1 * b ij.2) =
      a j * b d + ∑ i ∈ Finset.range j, a (j - (i+1)) * b (d+(i+1)) := by
  rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Prod.swap]
  rw [show (d+j).succ = d + (j+1) by omega, Finset.sum_range_add]
  have hz : (∑ i ∈ Finset.range d, a (d + j - i) * b i) = 0 := by
    exact Finset.sum_eq_zero fun i hi => by rw [hb i (Finset.mem_range.mp hi), mul_zero]
  rw [hz, zero_add, Finset.sum_range_succ']
  simp [Nat.add_sub_add_left, add_comm]

/-- All sufficiently accurate approximants have the same diagonal jet of order `j`. -/
private theorem stabilized_coefficients
    (F G : FormalMultilinearSeries ℝ E ℝ) (H : ℕ → FormalMultilinearSeries ℝ E ℝ)
    (d : ℕ) (hG : ∀ i < d, ∀ x : E, G i (fun _ => x) = 0)
    (hconv : ∀ n k : ℕ, k ≤ n → ∀ x : E, F k (fun _ => x) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
        H n ij.1 (fun _ => x) * G ij.2 (fun _ => x))
    (v : E) {δ : ℝ} (hδ : 0 < δ)
    (hv : ∀ x : E, ‖x - v‖ < δ → G d (fun _ => x) ≠ 0) :
    ∀ j n : ℕ, d+j ≤ n → ∀ x : E,
      H n j (fun _ => x) = H (d+j) j (fun _ => x) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro n hn
    apply diag_eq_of_ball _ _ v hδ
    intro x hx
    have he := (hconv n (d+j) hn x).symm.trans (hconv (d+j) (d+j) le_rfl x)
    rw [antidiagonal_shift (fun i => H n i (fun _ => x)) (fun i => G i (fun _ => x))
          d j (fun i hi => hG i hi x),
        antidiagonal_shift (fun i => H (d+j) i (fun _ => x)) (fun i => G i (fun _ => x))
          d j (fun i hi => hG i hi x)] at he
    have htail :
        (∑ i ∈ Finset.range j, H n (j-(i+1)) (fun _ => x) * G (d+(i+1)) (fun _ => x)) =
        ∑ i ∈ Finset.range j, H (d+j) (j-(i+1)) (fun _ => x) * G (d+(i+1)) (fun _ => x) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hil := Finset.mem_range.mp hi
      have hlt : j-(i+1) < j := by omega
      rw [ih _ hlt n (by omega) x, ih _ hlt (d+j) (by omega) x]
    rw [htail] at he
    exact mul_right_cancel₀ (hv x hx) (add_right_cancel he)

private theorem diag_geom_bound (F G : FormalMultilinearSeries ℝ E ℝ)
    (hp : 0 < F.radius) (hq : 0 < G.radius) (d : ℕ) (v : E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A L : ℝ, 0 < A ∧ 0 < L ∧ ∀ (j : ℕ) (x : E), ‖x - v‖ < δ →
      ‖F (d+j) (fun _ => x)‖ ≤ A * L ^ j ∧ ‖G (d+j) (fun _ => x)‖ ≤ A * L ^ j := by
  obtain ⟨Ap, Rp, hAp, hRp, hp⟩ := F.le_mul_pow_of_radius_pos hp
  obtain ⟨Aq, Rq, hAq, hRq, hq⟩ := G.le_mul_pow_of_radius_pos hq
  let L := max Rp Rq * (‖v‖ + δ)
  let A := max Ap Aq * L ^ d
  have hL : 0 < L := mul_pos (lt_max_of_lt_left hRp) (by positivity)
  have hA : 0 < A := mul_pos (lt_max_of_lt_left hAp) (pow_pos hL _)
  refine ⟨A, L, hA, hL, fun j x hx => ?_⟩
  have hxnorm : ‖x‖ ≤ ‖v‖ + δ := by
    calc
      ‖x‖ = ‖(x - v) + v‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - v‖ + ‖v‖ := norm_add_le ..
      _ ≤ ‖v‖ + δ := by linarith
  have hbound (P : FormalMultilinearSeries ℝ E ℝ) (C R : ℝ) (hC : 0 < C) (hR : 0 < R)
      (hC' : C ≤ max Ap Aq) (hR' : R ≤ max Rp Rq) (hP : ∀ n, ‖P n‖ ≤ C * R ^ n) :
      ‖P (d+j) (fun _ => x)‖ ≤ A * L ^ j := by
    calc
      ‖P (d+j) (fun _ => x)‖ ≤ ‖P (d+j)‖ * ‖x‖ ^ (d+j) := diag_bound _ _
      _ ≤ (C * R ^ (d+j)) * ‖x‖ ^ (d+j) :=
        mul_le_mul_of_nonneg_right (hP _) (by positivity)
      _ = C * (R * ‖x‖) ^ (d+j) := by rw [mul_pow, mul_assoc]
      _ ≤ max Ap Aq * L ^ (d+j) := by
        dsimp [L]
        gcongr
      _ = A * L ^ j := by rw [pow_add]; simp [A, mul_assoc]
  exact ⟨hbound F Ap Rp hAp hRp (le_max_left ..) (le_max_left ..) hp,
    hbound G Aq Rq hAq hRq (le_max_right ..) (le_max_right ..) hq⟩

/-- The convolution recurrence has a geometric majorant when the constant divisor is separated
from zero. -/
private theorem quotient_bound (F G Q : ℕ → ℝ) (A L η s : ℝ)
    (hA : 0 < A) (hL : 0 < L) (hη : 0 < η) (hs : 0 < s) (hs₂ : s ≤ 1/2)
    (hsA : 2 * A * s ≤ η / 2)
    (hf : ∀ j, ‖F j‖ ≤ A * L ^ j) (hg : ∀ j, ‖G j‖ ≤ A * L ^ j) (h0 : η ≤ ‖G 0‖)
    (hrec : ∀ j, F j = Q j * G 0 + ∑ i ∈ Finset.range j, Q (j-(i+1)) * G (i+1)) :
    ∀ j, ‖Q j‖ ≤ (2*A/η) * (L/s) ^ j := by
  let D := 2*A/η
  let R := L/s
  have hD : 0 < D := by dsimp [D]; positivity
  have hR : 0 < R := div_pos hL hs
  have hLR : L = R*s := by dsimp [R]; field_simp
  have hLRle : L ≤ R := by rw [hLR]; exact mul_le_of_le_one_right hR.le (by linarith)
  have hsum (j : ℕ) : (∑ i ∈ Finset.range j, s ^ (i+1)) ≤ 2*s := by
    simp only [pow_succ, ← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hs.le
    have hm := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-s by linarith)
      (Finset.sum_nonneg fun i (_ : i ∈ Finset.range j) => pow_nonneg hs.le i)
    nlinarith [geom_sum_mul_neg s j, pow_nonneg hs.le j]
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    change ‖Q j‖ ≤ D * R ^ j
    apply (le_of_mul_le_mul_right · hη)
    have htail :
        ‖∑ i ∈ Finset.range j, Q (j-(i+1)) * G (i+1)‖ ≤ D * R ^ j * (η/2) := by
      calc
        ‖∑ i ∈ Finset.range j, Q (j-(i+1)) * G (i+1)‖ ≤
            ∑ i ∈ Finset.range j, (D * R ^ j * A) * s ^ (i+1) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          have hij : i+1 ≤ j := Finset.mem_range.mp hi
          have hlt : j-(i+1) < j := by omega
          rw [norm_mul]
          calc
            ‖Q (j-(i+1))‖ * ‖G (i+1)‖ ≤ (D * R ^ (j-(i+1))) * (A * L ^ (i+1)) := by
              exact mul_le_mul (ih _ hlt) (hg _) (norm_nonneg _) (by positivity)
            _ = (D * R ^ j * A) * s ^ (i+1) := by
              rw [hLR, mul_pow]
              have hpow : R ^ (j-(i+1)) * R ^ (i+1) = R ^ j := by
                rw [← pow_add, Nat.sub_add_cancel hij]
              rw [← hpow]
              ring
        _ = (D * R ^ j * A) * (∑ i ∈ Finset.range j, s ^ (i+1)) := by rw [Finset.mul_sum]
        _ ≤ (D * R ^ j * A) * (2*s) := mul_le_mul_of_nonneg_left (hsum j) (by positivity)
        _ ≤ D * R ^ j * (η/2) := by
          rw [mul_assoc, show A * (2*s) = 2*A*s by ring]
          exact mul_le_mul_of_nonneg_left hsA (by positivity)
    have he : Q j * G 0 = F j - ∑ i ∈ Finset.range j, Q (j-(i+1)) * G (i+1) :=
      eq_sub_of_add_eq (hrec j).symm
    calc
      ‖Q j‖ * η ≤ ‖Q j‖ * ‖G 0‖ := mul_le_mul_of_nonneg_left h0 (norm_nonneg _)
      _ = ‖F j - ∑ i ∈ Finset.range j, Q (j-(i+1)) * G (i+1)‖ := by rw [← norm_mul, he]
      _ ≤ A * L ^ j + D * R ^ j * (η/2) := (norm_sub_le ..).trans (add_le_add (hf _) htail)
      _ ≤ A * R ^ j + D * R ^ j * (η/2) := by gcongr
      _ = D * R ^ j * η := by
        dsimp only [D]
        field_simp
        ring

/-- Sum the quotient coefficients on a small ball and extend by radial projection. -/
private theorem division_from_coefficients {f g : E → ℝ}
    (F G Q : FormalMultilinearSeries ℝ E ℝ)
    (hf : HasFPowerSeriesAt f F 0) (hg : HasFPowerSeriesAt g G 0)
    (hconv : ∀ k : ℕ, ∀ x : E, F k (fun _ => x) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
        Q ij.1 (fun _ => x) * G ij.2 (fun _ => x))
    {C B : ℝ} (hC : 0 < C) (hB : 0 < B)
    (hbound : ∀ (j : ℕ) (x : E), ‖Q j (fun _ => x)‖ ≤ C * (B * ‖x‖) ^ j) :
    ∃ h : E → ℝ, Continuous h ∧ ∀ᶠ x in 𝓝 (0 : E), f x = h x * g x := by
  let r : ℝ := (2 * B)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hBr : B * r = 1/2 := by dsimp [r]; field_simp
  let h₀ : E → ℝ := fun x => ∑' j, Q j (fun _ => x)
  have hmajor : Summable (fun j : ℕ => C * (1/2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  have hterm : ∀ (j : ℕ) (x : E), x ∈ Metric.closedBall (0 : E) r →
      ‖Q j (fun _ => x)‖ ≤ C * (1/2 : ℝ) ^ j := by
    intro j x hx
    have hxr : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    rw [← hBr]
    exact (hbound j x).trans (by gcongr)
  have hc : ContinuousOn h₀ (Metric.closedBall (0 : E) r) := by
    apply (tendstoUniformlyOn_tsum_nat hmajor hterm).continuousOn
    apply Filter.Eventually.frequently
    exact Filter.Eventually.of_forall fun n =>
      (continuous_finsetSum (Finset.range n) fun j _ => diag_continuous (Q j)).continuousOn
  let R : E → E := fun x => (r / max r ‖x‖) • x
  have hm (x : E) : 0 < max r ‖x‖ := hr.trans_le (le_max_left ..)
  have hR : Continuous R :=
    (continuous_const.div (continuous_const.max continuous_norm) fun x => (hm x).ne').smul
      continuous_id
  have hRmem (x : E) : R x ∈ Metric.closedBall (0 : E) r := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, show R x = _ by rfl, norm_smul,
      Real.norm_of_nonneg (div_nonneg hr.le (hm x).le)]
    calc
      r / max r ‖x‖ * ‖x‖ ≤ r / max r ‖x‖ * max r ‖x‖ := by gcongr; exact le_max_right ..
      _ = r := div_mul_cancel₀ _ (hm x).ne'
  have hRid (x : E) (hx : x ∈ Metric.closedBall (0 : E) r) : R x = x := by
    have hxr : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    simp [R, max_eq_left hxr, hr.ne']
  refine ⟨h₀ ∘ R, hc.comp_continuous hR hRmem, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : E) hr, hf.eventually_hasSum_sub,
    hg.eventually_hasSum_sub, Metric.eball_mem_nhds (0 : E) hg.radius_pos] with x hx hfx hgx hgr
  have hQ : Summable (fun j => ‖Q j (fun _ => x)‖) :=
    hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hterm j x hx)
  have hf' : (∑' j, F j (fun _ => x)) = f x := by simpa using hfx.tsum_eq
  have hg' : (∑' j, G j (fun _ => x)) = g x := by simpa using hgx.tsum_eq
  rw [Function.comp_apply, hRid x hx, ← hf', ← hg']
  change _ = (∑' j, Q j (fun _ => x)) * ∑' j, G j (fun _ => x)
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hQ (G.summable_norm_apply hgr)]
  exact tsum_congr fun j => hconv j x

theorem OMA.rootSolution_mo_437819 : type_of% @OMA.S_mo_437819.main := by
  intro X _ _ _ f g hf hg happ
  classical
  obtain ⟨F, hF⟩ := hf 0 (mem_univ _)
  obtain ⟨G, hG⟩ := hg 0 (mem_univ _)
  choose C h _hC hh hclose using happ
  have ha (n : ℕ) : AnalyticAt ℝ (h n) (0 : X) := hh n 0 (mem_univ _)
  choose H hH using ha
  have hconv (n k : ℕ) (hk : k ≤ n) (x : X) :
      F k (fun _ => x) =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
          H n ij.1 (fun _ => x) * G ij.2 (fun _ => x) := by
    refine diag_mul_jet hF hG (hH n) ?_ k hk x
    apply IsBigOWith.isBigO (c := C n)
    exact IsBigOWith.of_bound (Filter.Eventually.of_forall fun x => by
      rw [norm_pow, norm_norm, Real.norm_eq_abs]
      exact hclose n x)
  by_cases hnon : ∃ d : ℕ, ∃ v : X, G d (fun _ => v) ≠ 0
  · let d := Nat.find hnon
    obtain ⟨v, hv⟩ := Nat.find_spec hnon
    have hGzero (i : ℕ) (hi : i < d) (x : X) : G i (fun _ => x) = 0 := by
      by_contra hne
      exact Nat.find_min hnon hi ⟨x, hne⟩
    let η := ‖G d (fun _ => v)‖ / 2
    have hη : 0 < η := half_pos (norm_pos_iff.mpr hv)
    have hηv : η < ‖G d (fun _ => v)‖ := by dsimp [η]; exact half_lt_self (norm_pos_iff.mpr hv)
    have hnb : {x : X | η < ‖G d (fun _ => x)‖} ∈ 𝓝 v :=
      (isOpen_lt continuous_const (diag_continuous (G d)).norm).mem_nhds hηv
    obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp hnb
    have hlow (x : X) (hx : ‖x - v‖ < δ) : η ≤ ‖G d (fun _ => x)‖ :=
      le_of_lt (hδball (by simpa [Metric.mem_ball, dist_eq_norm] using hx))
    have hne (x : X) (hx : ‖x - v‖ < δ) : G d (fun _ => x) ≠ 0 :=
      norm_pos_iff.mp (hη.trans_le (hlow x hx))
    have hstable := stabilized_coefficients F G H d hGzero hconv v hδ hne
    let Q : FormalMultilinearSeries ℝ X ℝ := fun j => H (d+j) j
    have hconvQ (k : ℕ) (x : X) :
        F k (fun _ => x) =
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
            Q ij.1 (fun _ => x) * G ij.2 (fun _ => x) := by
      rw [hconv k k le_rfl]
      refine Finset.sum_congr rfl fun ij hij => ?_
      by_cases hi : ij.2 < d
      · simp [hGzero ij.2 hi x]
      · have hij' := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        rw [hstable ij.1 k (by omega) x]
    have hrec (x : X) (j : ℕ) :
        F (d+j) (fun _ => x) = Q j (fun _ => x) * G d (fun _ => x) +
          ∑ i ∈ Finset.range j, Q (j-(i+1)) (fun _ => x) * G (d+(i+1)) (fun _ => x) :=
      (hconvQ (d+j) x).trans <| antidiagonal_shift
        (fun i => Q i (fun _ => x)) (fun i => G i (fun _ => x)) d j (fun i hi => hGzero i hi x)
    obtain ⟨A, L, hA, hL, hgeom⟩ := diag_geom_bound F G hF.radius_pos hG.radius_pos d v hδ
    let s : ℝ := min (1/2) (η / (4*A))
    have hs : 0 < s := lt_min (by norm_num) (by positivity)
    have hs₂ : s ≤ 1/2 := min_le_left ..
    have hsA : 2*A*s ≤ η/2 := by
      calc
        2*A*s ≤ 2*A*(η / (4*A)) :=
          mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity)
        _ = η/2 := by field_simp <;> ring
    let D : ℝ := 2*A/η
    let R : ℝ := L/s
    have hD : 0 < D := by dsimp [D]; positivity
    have hR : 0 < R := div_pos hL hs
    have hlocal (j : ℕ) (x : X) (hx : ‖x - v‖ < δ) :
        ‖Q j (fun _ => x)‖ ≤ D * R ^ j :=
      quotient_bound (fun k => F (d+k) (fun _ => x)) (fun k => G (d+k) (fun _ => x))
        (fun k => Q k (fun _ => x)) A L η s hA hL hη hs hs₂ hsA
        (fun k => (hgeom k x hx).1) (fun k => (hgeom k x hx).2) (hlow x hx) (hrec x) j
    let B : ℝ := R * (2 * Real.exp 1 / δ)
    have hB : 0 < B := by dsimp [B]; positivity
    refine division_from_coefficients F G Q hF hG hconvQ (mul_pos hD (Real.exp_pos 1)) hB ?_
    intro j x
    have hunit (y : X) (hy : ‖y‖ ≤ 1) :
        ‖Q j (fun _ => y)‖ ≤ (D * Real.exp 1) * B ^ j := by
      have he := diag_bound_of_ball (Q j) v hδ (B := D * R ^ j) (by positivity) (hlocal j) y hy
      convert he using 1
      dsimp [B]
      rw [mul_pow]
      ring
    exact (diag_bound_of_unit_ball (Q j) hunit x).trans_eq (by simp only [B, mul_pow, mul_assoc])
  · have hGzero (i : ℕ) (x : X) : G i (fun _ => x) = 0 := by
      by_contra hne
      exact hnon ⟨i, x, hne⟩
    have hFzero (i : ℕ) (x : X) : F i (fun _ => x) = 0 := by
      rw [hconv i i le_rfl]
      simp [hGzero]
    refine ⟨fun _ => 0, continuous_const, ?_⟩
    filter_upwards [hF.eventually_hasSum_sub] with x hx
    simpa [hFzero] using hx.tsum_eq.symm

-- Step R1.H2 follows from the parent's conclusion: near 0, f = h * g with h continuous,
-- so at every nearby point y the quotient f / g tends to h y off the zero set of g.
open Filter Topology in
theorem OMA.solution : OMA.R_mo_437819_R1.H2 := by
  intro X _ _ _ _ f g hf hg happ _ _ _
  obtain ⟨h, hc, hfg⟩ := OMA.rootSolution_mo_437819 X f g hf hg happ
  filter_upwards [hfg.eventually_nhds] with y hy _
  refine ⟨h y, ?_⟩
  have h1 : Tendsto h (𝓝[{x | g x ≠ 0}] y) (𝓝 (h y)) :=
    (hc.tendsto y).mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hy, self_mem_nhdsWithin] with x hx hgx
  rw [hx]
  exact (mul_div_cancel_right₀ (h x) hgx).symm
