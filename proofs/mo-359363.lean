-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_359363

namespace MO359363Proof

open OMA.S_mo_359363
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise InnerProductSpace

/-! ### Section 1: Basic properties of `encode`, `decode`, `pair`, `entrySum`, `phase`, `hermPart` -/

private lemma decode_encode {n : ℕ} (A : Mat n) : decode (encode A) = A := by
  ext i j
  simp [decode, encode]

private lemma encode_decode {n : ℕ} (x : HSpace n) : encode (decode x) = x := by
  ext ⟨i, j, b⟩
  cases b <;> simp [decode, encode]

private lemma decode_zero {n : ℕ} : decode (0 : HSpace n) = 0 := by
  ext i j
  exact Complex.ext (by simp [decode]) (by simp [decode])

private lemma encode_zero {n : ℕ} : encode (0 : Mat n) = 0 := by
  ext ⟨i, j, b⟩
  cases b <;> simp [encode]

private lemma decode_add {n : ℕ} (x y : HSpace n) : decode (x + y) = decode x + decode y := by
  ext i j
  exact Complex.ext (by simp [decode]) (by simp [decode])

private lemma decode_sub {n : ℕ} (x y : HSpace n) : decode (x - y) = decode x - decode y := by
  ext i j
  exact Complex.ext (by simp [decode]) (by simp [decode])

private lemma decode_smul {n : ℕ} (c : ℝ) (x : HSpace n) : decode (c • x) = c • decode x := by
  ext i j
  exact Complex.ext (by simp [decode, Complex.real_smul]) (by simp [decode, Complex.real_smul])

private lemma encode_add {n : ℕ} (A B : Mat n) : encode (A + B) = encode A + encode B := by
  ext ⟨i, j, b⟩
  cases b <;> simp [encode]

private lemma encode_sub {n : ℕ} (A B : Mat n) : encode (A - B) = encode A - encode B := by
  ext ⟨i, j, b⟩
  cases b <;> simp [encode]

private lemma encode_smul {n : ℕ} (c : ℝ) (A : Mat n) : encode (c • A) = c • encode A := by
  ext ⟨i, j, b⟩
  cases b <;> simp [encode, Complex.real_smul]

private lemma continuous_decode {n : ℕ} : Continuous (@decode n) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h1 : Continuous fun x : HSpace n => x (i, j, false) :=
    PiLp.continuous_apply 2 (fun _ : Fin n × Fin n × Bool => ℝ) (i, j, false)
  have h2 : Continuous fun x : HSpace n => x (i, j, true) :=
    PiLp.continuous_apply 2 (fun _ : Fin n × Fin n × Bool => ℝ) (i, j, true)
  have heq : (fun x : HSpace n => decode x i j) =
      fun x => (x (i, j, false) : ℂ) + (x (i, j, true) : ℂ) * Complex.I := by
    ext x
    exact Complex.ext (by simp [decode]) (by simp [decode])
  rw [heq]
  exact (Complex.continuous_ofReal.comp h1).add
    ((Complex.continuous_ofReal.comp h2).mul continuous_const)

private lemma inner_encode {n : ℕ} (Y X : Mat n) : ⟪encode Y, encode X⟫_ℝ = pair Y X := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp only [encode, WithLp.ofLp_toLp, ↓reduceIte, Bool.false_eq_true, RCLike.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma inner_eq_pair_decode {n : ℕ} (y x : HSpace n) :
    ⟪y, x⟫_ℝ = pair (decode y) (decode x) := by
  conv_lhs => rw [← encode_decode y, ← encode_decode x]
  exact inner_encode (decode y) (decode x)

private lemma norm_sq_encode {n : ℕ} (X : Mat n) :
    ‖encode X‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ‖X i j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_encode]
  unfold pair
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply,
    ← Complex.normSq_eq_norm_sq]
  ring

private lemma norm_sq_encode_le {n : ℕ} (X : Mat n) :
    ‖encode X‖ ^ 2 ≤ ((n : ℝ) * ‖X‖) ^ 2 := by
  rw [norm_sq_encode]
  calc ∑ i : Fin n, ∑ j : Fin n, ‖X i j‖ ^ 2
      ≤ ∑ _i : Fin n, ∑ _j : Fin n, ‖X‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_entry_le_entrywise_sup_norm X) 2
    _ = ((n : ℝ) * ‖X‖) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma pair_zero_left {n : ℕ} (X : Mat n) : pair 0 X = 0 := by
  simp [pair]

private lemma pair_zero_right {n : ℕ} (Y : Mat n) : pair Y 0 = 0 := by
  simp [pair]

private lemma pair_add_right {n : ℕ} (Y X Z : Mat n) : pair Y (X + Z) = pair Y X + pair Y Z := by
  simp [pair, mul_add, Finset.sum_add_distrib]

private lemma pair_sub_right {n : ℕ} (Y X Z : Mat n) : pair Y (X - Z) = pair Y X - pair Y Z := by
  simp [pair, mul_sub, Finset.sum_sub_distrib]

private lemma pair_add_left {n : ℕ} (Y Z X : Mat n) : pair (Y + Z) X = pair Y X + pair Z X := by
  simp [pair, add_mul, Finset.sum_add_distrib]

private lemma pair_sub_left {n : ℕ} (Y Z X : Mat n) : pair (Y - Z) X = pair Y X - pair Z X := by
  simp [pair, sub_mul, Finset.sum_sub_distrib]

private lemma pair_neg_left {n : ℕ} (Y X : Mat n) : pair (-Y) X = -pair Y X := by
  unfold pair
  simp_rw [Matrix.neg_apply, star_neg, neg_mul, Complex.neg_re, Finset.sum_neg_distrib]

private lemma pair_smul_left {n : ℕ} (c : ℝ) (Y X : Mat n) : pair (c • Y) X = c * pair Y X := by
  unfold pair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.smul_apply, Complex.real_smul, star_mul, Complex.star_def,
    Complex.conj_ofReal]
  rw [show starRingEnd ℂ (Y i j) * (c : ℂ) * X i j = (c : ℂ) * (starRingEnd ℂ (Y i j) * X i j) by ring,
    Complex.re_ofReal_mul]

private lemma pair_smul_right {n : ℕ} (c : ℝ) (Y X : Mat n) : pair Y (c • X) = c * pair Y X := by
  simp only [pair, Matrix.smul_apply, Complex.real_smul, mul_left_comm, Complex.re_ofReal_mul,
    Finset.mul_sum]

private lemma pair_eq_trace_re {n : ℕ} (Y X : Mat n) :
    pair Y X = (Y.conjTranspose * X).trace.re := by
  unfold pair
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.conjTranspose_apply]

private lemma pair_conjTranspose_left_of_herm {n : ℕ} {X : Mat n} (hX : X.IsHermitian) (Y : Mat n) :
    pair Y.conjTranspose X = pair Y X := by
  unfold pair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : X j i = star (X i j) := by
    have := congrFun (congrFun hX.eq j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  rw [Matrix.conjTranspose_apply, star_star, hij]
  have := Complex.conj_re (Y i j * star (X i j))
  simp [mul_comm] at this ⊢

private lemma pair_hermPart_left_of_herm {n : ℕ} {X : Mat n} (hX : X.IsHermitian) (Y : Mat n) :
    pair (hermPart Y) X = pair Y X := by
  unfold hermPart
  rw [pair_smul_left, pair_add_left, pair_conjTranspose_left_of_herm hX]
  ring

private lemma hermPart_isHermitian {n : ℕ} (B : Mat n) : (hermPart B).IsHermitian := by
  unfold hermPart Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
    star_trivial, add_comm]

private lemma hermPart_of_isHermitian {n : ℕ} {B : Mat n} (hB : B.IsHermitian) : hermPart B = B := by
  unfold hermPart
  rw [hB.eq]
  ext i j
  simp [Complex.real_smul]
  ring

private lemma entrySum_nonneg {n : ℕ} (A : Mat n) : 0 ≤ entrySum A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

private lemma entrySum_zero {n : ℕ} : entrySum (0 : Mat n) = 0 := by
  simp [entrySum]

private lemma entrySum_smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (A : Mat n) :
    entrySum (c • A) = c * entrySum A := by
  unfold entrySum
  simp only [Matrix.smul_apply, norm_smul, Real.norm_of_nonneg hc, Finset.mul_sum]

private lemma entrySum_hermPart_le {n : ℕ} (W : Mat n) : entrySum (hermPart W) ≤ entrySum W := by
  have h1 : entrySum (hermPart W) ≤ (1 / 2 : ℝ) * (entrySum W + entrySum W.conjTranspose) := by
    unfold entrySum hermPart
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [Matrix.smul_apply, Matrix.add_apply, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  have h2 : entrySum W.conjTranspose = entrySum W := by
    unfold entrySum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.conjTranspose_apply]
  linarith

private lemma entrySum_pos_of_ne_zero {n : ℕ} {W : Mat n} (hW : W ≠ 0) : 0 < entrySum W := by
  have hex : ∃ i j, W i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hW (Matrix.ext fun i j => h i j)
  obtain ⟨i₀, j₀, hne⟩ := hex
  have hpos : 0 < ‖W i₀ j₀‖ := norm_pos_iff.mpr hne
  have hle1 : ‖W i₀ j₀‖ ≤ ∑ j : Fin n, ‖W i₀ j‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (W i₀ j)) (Finset.mem_univ j₀)
  have hle2 : ∑ j : Fin n, ‖W i₀ j‖ ≤ entrySum W :=
    Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg (W i j)) (Finset.mem_univ i₀)
  linarith

private lemma norm_phase_le_one (z : ℂ) : ‖phase z‖ ≤ 1 := by
  unfold phase
  by_cases hz : z = 0
  · simp [hz]
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

private lemma norm_phase_of_ne_zero {z : ℂ} (hz : z ≠ 0) : ‖phase z‖ = 1 := by
  unfold phase
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

private lemma norm_smul_phase (z : ℂ) : ‖z‖ • phase z = z := by
  unfold phase
  by_cases hz : z = 0
  · simp [hz]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]

private lemma re_star_phase_mul_self (z : ℂ) : (star (phase z) * z).re = ‖z‖ := by
  unfold phase
  by_cases hz : z = 0
  · simp [hz]
  · have hpos : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    rw [Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [show starRingEnd ℂ z * ((‖z‖⁻¹ : ℝ) : ℂ) * z = ((‖z‖⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ z * z) by ring,
      Complex.re_ofReal_mul]
    have hre : (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.mul_re]
    rw [hre]
    field_simp [hpos]

private lemma re_star_mul_phase_self (z : ℂ) : (star z * phase z).re = ‖z‖ := by
  have h : (star z * phase z).re = (star (phase z) * z).re := by
    have := Complex.conj_re (star (phase z) * z)
    simp [mul_comm] at this ⊢
  rw [h, re_star_phase_mul_self]

private lemma re_star_phase_mul_le (z w : ℂ) : (star (phase z) * w).re ≤ ‖w‖ := by
  calc (star (phase z) * w).re
      ≤ ‖star (phase z) * w‖ := Complex.re_le_norm _
    _ = ‖phase z‖ * ‖w‖ := by simp
    _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (norm_phase_le_one z) (norm_nonneg w)
    _ = ‖w‖ := one_mul _

/-! ### Section 2: PSD cone properties and Part 1 (Strong duality & optimality certificate) -/

private lemma pair_posSemidef_nonneg {n : ℕ} {Y X : Mat n}
    (hY : Y.PosSemidef) (hX : X.PosSemidef) : 0 ≤ pair Y X := by
  open MatrixOrder in
  have hY' : (0 : Mat n) ≤ Y := hY.nonneg
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY'
  rw [pair_eq_trace_re, hY.isHermitian.eq, hC, Matrix.star_eq_conjTranspose, Matrix.mul_assoc,
    Matrix.trace_mul_comm]
  exact (RCLike.nonneg_iff.mp (hX.mul_mul_conjTranspose_same C).trace_nonneg).1

private lemma posSemidef_smul_real {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {X : Mat n}
    (hX : X.PosSemidef) : (c • X).PosSemidef := by
  have hc' : (0 : ℂ) ≤ (c : ℂ) := by
    exact_mod_cast hc
  have hEq : c • X = (c : ℂ) • X := by
    ext i j
    simp [Complex.real_smul]
  rw [hEq]
  exact hX.smul hc'

private lemma posSemidef_of_herm_pair_nonneg {n : ℕ} {W : Mat n} (hW : W.IsHermitian)
    (hpair : ∀ X : Mat n, X.PosSemidef → 0 ≤ pair W X) : W.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hW fun v => ?_
  have hstar : star (star v ⬝ᵥ W.mulVec v) = star v ⬝ᵥ W.mulVec v := by
    simp only [dotProduct, Matrix.mulVec, star_sum, star_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hij : star (W i j) = W j i := by
      have := congrFun (congrFun hW.eq j) i
      simpa [Matrix.conjTranspose_apply] using this
    rw [hij]
    simp only [Pi.star_apply, star_star]
    ring
  have him : (star v ⬝ᵥ W.mulVec v).im = 0 := by
    have := congrArg Complex.im hstar
    simp at this
    linarith
  have hre_eq : (star v ⬝ᵥ W.mulVec v).re = pair W (Matrix.vecMulVec v (star v)) := by
    unfold pair
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
      Complex.re_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hij : star (W j i) = W i j := by
      have := congrFun (congrFun hW.eq i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [hij]
    congr 1
    ring
  have hre : 0 ≤ (star v ⬝ᵥ W.mulVec v).re := by
    rw [hre_eq]
    exact hpair _ (Matrix.posSemidef_vecMulVec_self_star v)
  exact Complex.le_def.mpr ⟨hre, him.symm⟩

private lemma weak_duality {n : ℕ} (A : Mat n) {X Y : Mat n}
    (hX : X.PosSemidef) (hY : dualFeasible Y) : -pair Y A ≤ ‖A - X‖ := by
  have hYX : 0 ≤ pair Y X := pair_posSemidef_nonneg hY.1 hX
  have hsub : pair Y (X - A) ≤ entrySum Y * ‖A - X‖ := by
    unfold pair entrySum
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    calc (star (Y i j) * (X - A) i j).re
        ≤ ‖star (Y i j) * (X - A) i j‖ := Complex.re_le_norm _
      _ = ‖Y i j‖ * ‖(X - A) i j‖ := by simp
      _ ≤ ‖Y i j‖ * ‖X - A‖ :=
          mul_le_mul_of_nonneg_left (Matrix.norm_entry_le_entrywise_sup_norm (X - A)) (norm_nonneg _)
      _ = ‖Y i j‖ * ‖A - X‖ := by rw [norm_sub_rev]
  have hle1 : entrySum Y * ‖A - X‖ ≤ ‖A - X‖ := by
    calc entrySum Y * ‖A - X‖ ≤ 1 * ‖A - X‖ :=
          mul_le_mul_of_nonneg_right hY.2 (norm_nonneg _)
      _ = ‖A - X‖ := one_mul _
  rw [pair_sub_right] at hsub
  linarith

private lemma isClosed_posSemidef (n : ℕ) : IsClosed {X : Mat n | X.PosSemidef} := by
  have hset : {X : Mat n | X.PosSemidef} =
      (⋂ i : Fin n, ⋂ j : Fin n, {X : Mat n | star (X j i) = X i j}) ∩
      (⋂ v : Fin n → ℂ, {X : Mat n | 0 ≤ (star v ⬝ᵥ X.mulVec v).re ∧ (star v ⬝ᵥ X.mulVec v).im = 0}) := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · rintro ⟨hH, hQ⟩
      refine ⟨fun i j => ?_, fun v => ?_⟩
      · have := congrFun (congrFun hH.eq i) j
        simpa [Matrix.conjTranspose_apply] using this
      · have hv := Complex.le_def.mp (hQ v)
        exact ⟨hv.1, hv.2.symm⟩
    · rintro ⟨hH, hQ⟩
      refine ⟨?_, fun v => ?_⟩
      · ext i j
        simpa [Matrix.conjTranspose_apply] using hH i j
      · exact Complex.le_def.mpr ⟨(hQ v).1, (hQ v).2.symm⟩
  rw [hset]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    have hcont1 : Continuous fun X : Mat n => star (X j i) :=
      continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    have hcont2 : Continuous fun X : Mat n => X i j :=
      (continuous_apply j).comp (continuous_apply i)
    exact isClosed_eq hcont1 hcont2
  · refine isClosed_iInter fun v => ?_
    have hcont : Continuous fun X : Mat n => star v ⬝ᵥ X.mulVec v := by
      simp only [dotProduct, Matrix.mulVec]
      refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
      refine continuous_finsetSum _ fun j _ => ?_
      have hij : Continuous fun X : Mat n => X i j :=
        (continuous_apply j).comp (continuous_apply i)
      exact hij.mul continuous_const
    exact (isClosed_le continuous_const (Complex.continuous_re.comp hcont)).inter
      (isClosed_eq (Complex.continuous_im.comp hcont) continuous_const)

private lemma exists_minimizer {n : ℕ} (A : Mat n) :
    ∃ P : Mat n, P.PosSemidef ∧ ∀ Q : Mat n, Q.PosSemidef → ‖A - P‖ ≤ ‖A - Q‖ := by
  let S : Set (Mat n) := {X : Mat n | X.PosSemidef} ∩ Metric.closedBall A ‖A‖
  have hS_ne : S.Nonempty := by
    refine ⟨0, Matrix.PosSemidef.zero, ?_⟩
    simp [Metric.mem_closedBall, dist_eq_norm]
  have hS_compact : IsCompact S :=
    (isCompact_closedBall A ‖A‖).inter_left (isClosed_posSemidef n)
  have hcont : Continuous fun X : Mat n => ‖A - X‖ :=
    continuous_norm.comp (continuous_const.sub continuous_id)
  obtain ⟨P, hP_mem, hP_min⟩ := hS_compact.exists_isMinOn hS_ne hcont.continuousOn
  refine ⟨P, hP_mem.1, fun Q hQ => ?_⟩
  by_cases hle : ‖A - Q‖ ≤ ‖A‖
  · have hQ_mem : Q ∈ S := by
      refine ⟨hQ, ?_⟩
      simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hle
    exact hP_min hQ_mem
  · have hP0 : ‖A - P‖ ≤ ‖A - 0‖ :=
      hP_min ⟨Matrix.PosSemidef.zero, by simp [Metric.mem_closedBall, dist_eq_norm]⟩
    simp only [sub_zero] at hP0
    linarith

private lemma strong_dual_repr {n : ℕ} (f : StrongDual ℝ (HSpace n)) :
    ∃ W : Mat n, ∀ x : HSpace n, f x = pair W (decode x) := by
  let w : HSpace n := WithLp.toLp 2 (fun k => f (PiLp.single 2 k 1))
  refine ⟨decode w, fun x => ?_⟩
  have hx : x = ∑ k : Fin n × Fin n × Bool, x k • PiLp.single 2 k 1 := by
    ext k
    simp [Pi.single_apply]
  have hfx : f x = ⟪w, x⟫_ℝ := by
    conv_lhs => rw [hx]
    rw [map_sum]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [w, smul_eq_mul]
  rw [hfx, inner_eq_pair_decode]

private lemma part1 (n : ℕ) (A : Mat n) (hA : A.IsHermitian) :
    ∃ P Y : Mat n, P.PosSemidef ∧ dualFeasible Y ∧ -pair Y A = ‖A - P‖ ∧
      (∀ Z : Mat n, dualFeasible Z → -pair Z A ≤ -pair Y A) ∧
      ∀ X : Mat n, X.PosSemidef →
        ((∀ Q : Mat n, Q.PosSemidef → ‖A - X‖ ≤ ‖A - Q‖) ↔ ‖A - X‖ = -pair Y A) := by
  obtain ⟨P, hP_psd, hP_min⟩ := exists_minimizer A
  suffices hYex : ∃ Y : Mat n, dualFeasible Y ∧ -pair Y A = ‖A - P‖ by
    obtain ⟨Y, hY_feas, hY_eq⟩ := hYex
    refine ⟨P, Y, hP_psd, hY_feas, hY_eq, ?_, ?_⟩
    · intro Z hZ
      rw [hY_eq]
      exact weak_duality A hP_psd hZ
    · intro X hX
      constructor
      · intro hXmin
        have hle1 : ‖A - X‖ ≤ -pair Y A := by
          rw [hY_eq]
          exact hXmin P hP_psd
        have hle2 : -pair Y A ≤ ‖A - X‖ := weak_duality A hX hY_feas
        linarith
      · intro hXeq Q hQ
        rw [hXeq]
        exact weak_duality A hQ hY_feas
  set d := ‖A - P‖ with hd_def
  by_cases hd0 : d = 0
  · refine ⟨0, ⟨Matrix.PosSemidef.zero, by simp [entrySum]⟩, ?_⟩
    rw [pair_zero_left, neg_zero, hd0]
  have hd_pos : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
  let s : Set (HSpace n) := {x : HSpace n | ‖A - decode x‖ < d}
  let t : Set (HSpace n) := {x : HSpace n | (decode x).PosSemidef}
  have hs_open : IsOpen s := by
    have hcont : Continuous fun x : HSpace n => ‖A - decode x‖ :=
      continuous_norm.comp (continuous_const.sub continuous_decode)
    exact isOpen_lt hcont continuous_const
  have hs_conv : Convex ℝ s := by
    intro x hx y hy a b ha hb hab
    change ‖A - decode (a • x + b • y)‖ < d
    have hrew : A - decode (a • x + b • y) = a • (A - decode x) + b • (A - decode y) := by
      rw [decode_add, decode_smul, decode_smul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
      have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      calc A i j - ((a : ℂ) * decode x i j + (b : ℂ) * decode y i j)
          = ((a : ℂ) + (b : ℂ)) * A i j - ((a : ℂ) * decode x i j + (b : ℂ) * decode y i j) := by
              rw [habC, one_mul]
        _ = (a : ℂ) * (A i j - decode x i j) + (b : ℂ) * (A i j - decode y i j) := by ring
    rw [hrew]
    have h1 : ‖a • (A - decode x) + b • (A - decode y)‖ ≤
        a * ‖A - decode x‖ + b * ‖A - decode y‖ := by
      calc ‖a • (A - decode x) + b • (A - decode y)‖
          ≤ ‖a • (A - decode x)‖ + ‖b • (A - decode y)‖ := norm_add_le _ _
        _ = a * ‖A - decode x‖ + b * ‖A - decode y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hx' : ‖A - decode x‖ < d := hx
    have hy' : ‖A - decode y‖ < d := hy
    have h2 : a * ‖A - decode x‖ + b * ‖A - decode y‖ < d := by
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1]
        linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hlt1 : a * ‖A - decode x‖ < a * d := mul_lt_mul_of_pos_left hx' ha_pos
        have hle2 : b * ‖A - decode y‖ ≤ b * d := mul_le_mul_of_nonneg_left hy'.le hb
        nlinarith
    exact lt_of_le_of_lt h1 h2
  have ht_conv : Convex ℝ t := by
    intro x hx y hy a b ha hb _
    change (decode (a • x + b • y)).PosSemidef
    rw [decode_add, decode_smul, decode_smul]
    exact (posSemidef_smul_real ha hx).add (posSemidef_smul_real hb hy)
  have hdisj : Disjoint s t := by
    rw [Set.disjoint_left]
    intro x hxs hxt
    have hle : d ≤ ‖A - decode x‖ := hP_min (decode x) hxt
    exact not_lt_of_ge hle hxs
  obtain ⟨f, u, hfs, hft⟩ := geometric_hahn_banach_open hs_conv hs_open ht_conv hdisj
  obtain ⟨W, hW_repr⟩ := strong_dual_repr f
  have hu_le : u ≤ 0 := by
    have h0t : (0 : HSpace n) ∈ t := by
      change (decode (0 : HSpace n)).PosSemidef
      rw [decode_zero]
      exact Matrix.PosSemidef.zero
    have := hft 0 h0t
    simpa using this
  have hW_psd_pair : ∀ X : Mat n, X.PosSemidef → 0 ≤ pair W X := by
    intro X hX
    by_contra hlt
    push Not at hlt
    have hpos : 0 < -pair W X := by linarith
    have hne : pair W X ≠ 0 := by linarith
    set c : ℝ := (-u + 1) / (-pair W X)
    have hc_pos : 0 < c := div_pos (by linarith) hpos
    have hmem : encode (c • X) ∈ t := by
      change (decode (encode (c • X))).PosSemidef
      rw [decode_encode]
      exact posSemidef_smul_real hc_pos.le hX
    have hge : u ≤ f (encode (c • X)) := hft _ hmem
    rw [hW_repr, decode_encode, pair_smul_right] at hge
    have hc_mul : c * pair W X = u - 1 := by
      dsimp [c]
      field_simp [hne]
      ring
    linarith
  have hWA_neg : pair W A < 0 := by
    have hAs : encode A ∈ s := by
      change ‖A - decode (encode A)‖ < d
      rw [decode_encode, sub_self, norm_zero]
      exact hd_pos
    have := hfs _ hAs
    rw [hW_repr, decode_encode] at this
    linarith
  have hW_bound : d * entrySum W ≤ -pair W A := by
    have hlt_all : ∀ r : ℝ, 0 < r → r < 1 → r * (d * entrySum W) < -pair W A := by
      intro r hr0 hr1
      let B : Mat n := fun i j => ((r * d : ℝ) : ℂ) * phase (W i j)
      have hB_norm : ‖B‖ ≤ r * d := by
        rw [Matrix.norm_le_iff (by positivity)]
        intro i j
        change ‖((r * d : ℝ) : ℂ) * phase (W i j)‖ ≤ r * d
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        calc r * d * ‖phase (W i j)‖ ≤ r * d * 1 :=
              mul_le_mul_of_nonneg_left (norm_phase_le_one _) (by positivity)
          _ = r * d := mul_one _
      have hmem : encode (A + B) ∈ s := by
        change ‖A - decode (encode (A + B))‖ < d
        rw [decode_encode, show A - (A + B) = -B by abel, norm_neg]
        exact lt_of_le_of_lt hB_norm (by nlinarith)
      have hlt := hfs _ hmem
      rw [hW_repr, decode_encode, pair_add_right] at hlt
      have hWB : pair W B = r * d * entrySum W := by
        unfold pair entrySum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (star (W i j) * (((r * d : ℝ) : ℂ) * phase (W i j))).re = r * d * ‖W i j‖
        rw [mul_left_comm, Complex.re_ofReal_mul, re_star_mul_phase_self]
      linarith
    by_contra hgt
    push Not at hgt
    set α := d * entrySum W
    set β := -pair W A
    have hβ_pos : 0 < β := by linarith
    have hα_pos : 0 < α := lt_trans hβ_pos hgt
    set r := (β / α + 1) / 2
    have hr0 : 0 < r := by
      have : 0 < β / α := div_pos hβ_pos hα_pos
      dsimp [r]
      linarith
    have hr1 : r < 1 := by
      have : β / α < 1 := (div_lt_one hα_pos).mpr hgt
      dsimp [r]
      linarith
    have hcontra := hlt_all r hr0 hr1
    have hrα : r * α = (β + α) / 2 := by
      dsimp [r]
      field_simp [hα_pos.ne']
    linarith
  let W' : Mat n := hermPart W
  have hW'_herm : W'.IsHermitian := hermPart_isHermitian W
  have hW'_psd : W'.PosSemidef := by
    refine posSemidef_of_herm_pair_nonneg hW'_herm fun X hX => ?_
    rw [pair_hermPart_left_of_herm hX.isHermitian]
    exact hW_psd_pair X hX
  have hW'_pairA : pair W' A = pair W A := pair_hermPart_left_of_herm hA W
  have hW'_ne : W' ≠ 0 := by
    intro h0
    rw [h0, pair_zero_left] at hW'_pairA
    linarith
  have hW'_sum_pos : 0 < entrySum W' := entrySum_pos_of_ne_zero hW'_ne
  have hW'_sum_le : entrySum W' ≤ entrySum W := entrySum_hermPart_le W
  let Y : Mat n := (entrySum W')⁻¹ • W'
  have hY_psd : Y.PosSemidef := posSemidef_smul_real (inv_nonneg.mpr hW'_sum_pos.le) hW'_psd
  have hY_sum : entrySum Y = 1 := by
    dsimp [Y]
    rw [entrySum_smul (inv_nonneg.mpr hW'_sum_pos.le), inv_mul_cancel₀ hW'_sum_pos.ne']
  have hY_feas : dualFeasible Y := ⟨hY_psd, hY_sum.le⟩
  refine ⟨Y, hY_feas, ?_⟩
  have hle_weak : -pair Y A ≤ d := weak_duality A hP_psd hY_feas
  have hge : d ≤ -pair Y A := by
    dsimp [Y]
    rw [pair_smul_left, hW'_pairA, ← mul_neg]
    have h1 : d * entrySum W' ≤ d * entrySum W := mul_le_mul_of_nonneg_left hW'_sum_le hd_pos.le
    have h2 : d * entrySum W' ≤ -pair W A := le_trans h1 hW_bound
    have h3 : (entrySum W')⁻¹ * (d * entrySum W') ≤ (entrySum W')⁻¹ * (-pair W A) :=
      mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hW'_sum_pos.le)
    have h4 : (entrySum W')⁻¹ * (d * entrySum W') = d := by
      field_simp [hW'_sum_pos.ne']
    linarith
  linarith

/-! ### Section 3: Spectral projection, subgradient properties, and Parts 2 & 3 -/

private lemma spectralClip_posSemidef {n : ℕ} (B : Mat n) : (spectralClip B).PosSemidef := by
  open MatrixOrder in
  exact Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg (hermPart B))

private lemma clipStep_posSemidef {n : ℕ} (x : HSpace n) : (decode (clipStep x)).PosSemidef := by
  unfold clipStep
  rw [decode_encode]
  exact spectralClip_posSemidef (decode x)

private lemma clipStep_nonexpansive_sq {n : ℕ} (x z : HSpace n) (hz : (decode z).PosSemidef) :
    ‖clipStep x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
  let B := decode x
  let H := hermPart B
  let P := spectralClip B
  let Z := decode z
  have hP_psd : P.PosSemidef := spectralClip_posSemidef B
  have hinner_nonpos : ⟪x - clipStep x, z - clipStep x⟫_ℝ ≤ 0 := by
    rw [inner_eq_pair_decode, decode_sub, decode_sub]
    have hclip : decode (clipStep x) = P := by
      unfold clipStep
      rw [decode_encode]
    rw [hclip]
    have hZP_herm : (Z - P).IsHermitian := hz.isHermitian.sub hP_psd.isHermitian
    rw [← pair_hermPart_left_of_herm hZP_herm]
    have hHsub : hermPart (B - P) = H - P := by
      have hlin : hermPart (B - P) = hermPart B - hermPart P := by
        unfold hermPart
        rw [Matrix.conjTranspose_sub, sub_add_sub_comm, smul_sub]
      rw [hlin, hermPart_of_isHermitian hP_psd.isHermitian]
    rw [hHsub]
    open MatrixOrder in
    have hH_sa : IsSelfAdjoint H := hermPart_isHermitian B
    let N : Mat n := H⁻
    have hN_psd : N.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg H)
    have hdecomp : H - P = -N := by
      have hsub := CFC.posPart_sub_negPart H hH_sa
      change P - N = H at hsub
      rw [← hsub]
      abel
    rw [hdecomp, pair_neg_left, pair_sub_right]
    have hNP : pair N P = 0 := by
      rw [pair_eq_trace_re, hN_psd.isHermitian.eq]
      have hmul : N * P = 0 := CFC.negPart_mul_posPart H
      rw [hmul, Matrix.trace_zero, Complex.zero_re]
    have hNZ : 0 ≤ pair N Z := pair_posSemidef_nonneg hN_psd hz
    linarith
  have hexp : ‖x - z‖ ^ 2 = ‖x - clipStep x‖ ^ 2 - 2 * ⟪x - clipStep x, z - clipStep x⟫_ℝ +
      ‖clipStep x - z‖ ^ 2 := by
    have hsplit : x - z = (x - clipStep x) - (z - clipStep x) := by abel
    rw [hsplit, norm_sub_sq_real]
    have hrev : ‖z - clipStep x‖ = ‖clipStep x - z‖ := norm_sub_rev z (clipStep x)
    rw [hrev]
  have hsq_nonneg : 0 ≤ ‖x - clipStep x‖ ^ 2 := sq_nonneg _
  linarith

private lemma mem_indices {n : ℕ} (ij : Fin n × Fin n) : ij ∈ indices n := by
  rcases ij with ⟨i, j⟩
  unfold indices
  exact List.mem_product.mpr ⟨List.mem_finRange i, List.mem_finRange j⟩

private lemma norm_largest_eq {n : ℕ} (B : Mat (n + 1)) :
    ‖B (largest B).1 (largest B).2‖ = ‖B‖ := by
  have hne : indices (n + 1) ≠ [] := by
    intro h
    have hmem := mem_indices ((0 : Fin (n + 1)), (0 : Fin (n + 1)))
    rw [h] at hmem
    simp at hmem
  let f : Fin (n + 1) × Fin (n + 1) → ℝ := fun ij => ‖B ij.1 ij.2‖
  have harg_ne : (indices (n + 1)).argmax f ≠ none := by
    rw [ne_eq, List.argmax_eq_none]
    exact hne
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp harg_ne
  have hlarg : largest B = m := by
    unfold largest
    change ((indices (n + 1)).argmax f).getD (0, 0) = m
    rw [hm]
    rfl
  rw [hlarg]
  refine le_antisymm (Matrix.norm_entry_le_entrywise_sup_norm B) ?_
  rw [Matrix.norm_le_iff (norm_nonneg _)]
  intro i j
  exact List.le_of_mem_argmax (f := f) (mem_indices (i, j)) (Option.mem_def.mpr hm)

private lemma inner_entryGradient {n : ℕ} (i j : Fin n) (z : ℂ) (y : HSpace n) :
    ⟪entryGradient i j z, y⟫_ℝ = (star z * decode y i j).re := by
  unfold entryGradient
  rw [inner_add_left]
  have hsingle : ∀ (k : Fin n × Fin n × Bool) (a : ℝ), ⟪PiLp.single 2 k a, y⟫_ℝ = a * y k := by
    intro k a
    rw [PiLp.inner_apply]
    simp [PiLp.single_apply, mul_comm]
  rw [hsingle, hsingle]
  simp only [decode, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma norm_sq_entryGradient {n : ℕ} (i j : Fin n) (z : ℂ) :
    ‖entryGradient i j z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_entryGradient]
  have hdec : decode (entryGradient i j z) i j = z := by
    apply Complex.ext
    · simp [decode, entryGradient]
    · simp [decode, entryGradient]
  rw [hdec, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma norm_gradient_le_one {n : ℕ} (A : Mat (n + 1)) (x : HSpace (n + 1)) :
    ‖gradient A x‖ ≤ 1 := by
  unfold gradient
  have hsq : ‖entryGradient (largest (decode x - A)).1 (largest (decode x - A)).2
      (phase ((decode x - A) (largest (decode x - A)).1 (largest (decode x - A)).2))‖ ^ 2 ≤ 1 ^ 2 := by
    rw [norm_sq_entryGradient]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_phase_le_one _) 2
  nlinarith [norm_nonneg (entryGradient (largest (decode x - A)).1 (largest (decode x - A)).2
      (phase ((decode x - A) (largest (decode x - A)).1 (largest (decode x - A)).2)))]

private lemma subgradient_ineq {n : ℕ} (A : Mat (n + 1)) (x z : HSpace (n + 1)) :
    objective A x - objective A z ≤ ⟪gradient A x, x - z⟫_ℝ := by
  unfold gradient objective
  set D := decode x - A
  set ij := largest D
  rw [inner_entryGradient, decode_sub]
  have hsplit : decode x ij.1 ij.2 - decode z ij.1 ij.2 =
      D ij.1 ij.2 - (decode z - A) ij.1 ij.2 := by
    simp [D]
  rw [show (decode x - decode z) ij.1 ij.2 = D ij.1 ij.2 - (decode z - A) ij.1 ij.2 from hsplit]
  rw [mul_sub, Complex.sub_re, re_star_phase_mul_self]
  have hmax : ‖D ij.1 ij.2‖ = ‖D‖ := norm_largest_eq D
  have hbound : (star (phase (D ij.1 ij.2)) * (decode z - A) ij.1 ij.2).re ≤ ‖decode z - A‖ :=
    le_trans (re_star_phase_mul_le _ _) (Matrix.norm_entry_le_entrywise_sup_norm (decode z - A))
  linarith

private lemma streamState_zero {n : ℕ} (A : Mat (n + 1)) (η : ℝ) :
    streamState A η 0 = (0, 0) := rfl

private lemma streamState_succ {n : ℕ} (A : Mat (n + 1)) (η : ℝ) (T : ℕ) :
    streamState A η (T + 1) =
      let s := streamState A η T
      (clipStep (s.1 - η • gradient A s.1),
        if objective A s.1 < objective A s.2 then s.1 else s.2) := by
  unfold streamState
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private lemma streamState_invariant {n : ℕ} (A : Mat (n + 1)) {η : ℝ} (hη : 0 ≤ η)
    (z : HSpace (n + 1)) (hz : (decode z).PosSemidef) (T : ℕ) :
    (decode (streamState A η T).1).PosSemidef ∧
    (decode (streamState A η T).2).PosSemidef ∧
    objective A (streamState A η T).2 ≤ objective A 0 ∧
    2 * η * (T : ℝ) * (objective A (streamState A η T).2 - objective A z) +
      ‖(streamState A η T).1 - z‖ ^ 2 ≤ ‖z‖ ^ 2 + (T : ℝ) * η ^ 2 := by
  induction T with
  | zero =>
    rw [streamState_zero]
    refine ⟨?_, ?_, le_rfl, ?_⟩
    · rw [decode_zero]; exact Matrix.PosSemidef.zero
    · rw [decode_zero]; exact Matrix.PosSemidef.zero
    · simp
  | succ T ih =>
    rcases ih with ⟨hx_psd, hk_psd, hk_le0, hpot⟩
    rw [streamState_succ]
    set s := streamState A η T
    set x := s.1
    set k := s.2
    set x' := clipStep (x - η • gradient A x)
    set k' := if objective A x < objective A k then x else k
    have hx'_psd : (decode x').PosSemidef := clipStep_posSemidef _
    have hk'_psd : (decode k').PosSemidef := by
      dsimp [k']
      split_ifs
      · exact hx_psd
      · exact hk_psd
    have hk'_le_k : objective A k' ≤ objective A k := by
      dsimp [k']
      split_ifs with h
      · exact h.le
      · exact le_rfl
    have hk'_le_x : objective A k' ≤ objective A x := by
      dsimp [k']
      split_ifs with h
      · exact le_rfl
      · exact le_of_not_gt h
    have hk'_le0 : objective A k' ≤ objective A 0 := le_trans hk'_le_k hk_le0
    have hstep_sq : ‖x' - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 - 2 * η * (objective A x - objective A z) + η ^ 2 := by
      have h1 : ‖x' - z‖ ^ 2 ≤ ‖(x - η • gradient A x) - z‖ ^ 2 :=
        clipStep_nonexpansive_sq _ z hz
      have hrew : (x - η • gradient A x) - z = (x - z) - η • gradient A x := by abel
      rw [hrew] at h1
      rw [norm_sub_sq_real (x - z) (η • gradient A x)] at h1
      have h2 : ⟪x - z, η • gradient A x⟫_ℝ = η * ⟪gradient A x, x - z⟫_ℝ := by
        rw [inner_smul_right, real_inner_comm]
      have h3 : ‖η • gradient A x‖ ^ 2 ≤ η ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg hη, mul_pow]
        have hg : ‖gradient A x‖ ^ 2 ≤ 1 := by
          have := norm_gradient_le_one A x
          nlinarith [norm_nonneg (gradient A x)]
        nlinarith [sq_nonneg η]
      have h4 : η * (objective A x - objective A z) ≤ η * ⟪gradient A x, x - z⟫_ℝ :=
        mul_le_mul_of_nonneg_left (subgradient_ineq A x z) hη
      linarith
    have hmono1 : 2 * η * (T : ℝ) * (objective A k' - objective A z) ≤
        2 * η * (T : ℝ) * (objective A k - objective A z) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hmono2 : 2 * η * (objective A k' - objective A z) ≤
        2 * η * (objective A x - objective A z) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine ⟨hx'_psd, hk'_psd, hk'_le0, ?_⟩
    push_cast
    linarith

private lemma part2 (n : ℕ) (A : Mat (n + 1)) (_hA : A.IsHermitian) (T : ℕ) (hT : 0 < T) :
    (streamApprox A T).PosSemidef ∧ ∀ Z : Mat (n + 1), Z.PosSemidef →
      ‖A - streamApprox A T‖ ≤ ‖A - Z‖ + descentRadius A / Real.sqrt T := by
  set R := descentRadius A
  have hR_nonneg : 0 ≤ R := by
    unfold R descentRadius
    positivity
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  set η := R / Real.sqrt T
  have hη_nonneg : 0 ≤ η := div_nonneg hR_nonneg hsqrt_pos.le
  have hinv0 := streamState_invariant A hη_nonneg 0 (by rw [decode_zero]; exact Matrix.PosSemidef.zero) T
  refine ⟨hinv0.2.1, fun Z hZ => ?_⟩
  have happrox_obj : ‖A - streamApprox A T‖ = objective A (streamState A η T).2 := by
    unfold streamApprox objective
    rw [norm_sub_rev]
  rw [happrox_obj]
  by_cases hZA : ‖A‖ ≤ ‖A - Z‖
  · have hobj0 : objective A 0 = ‖A‖ := by
      unfold objective
      rw [decode_zero, zero_sub, norm_neg]
    have hle0 : objective A (streamState A η T).2 ≤ ‖A‖ := hobj0 ▸ hinv0.2.2.1
    linarith
  · push Not at hZA
    have hA_pos : 0 < ‖A‖ := lt_of_le_of_lt (norm_nonneg _) hZA
    have hR_pos : 0 < R := by
      unfold R descentRadius
      positivity
    have hZ_norm : ‖Z‖ ≤ 2 * ‖A‖ := by
      have h1 : ‖Z‖ = ‖A - (A - Z)‖ := by congr 1; abel
      rw [h1]
      exact le_trans (norm_sub_le A (A - Z)) (by linarith)
    have hZ_sq : ‖encode Z‖ ^ 2 ≤ R ^ 2 := by
      have h1 : ‖encode Z‖ ^ 2 ≤ (((n + 1 : ℕ) : ℝ) * ‖Z‖) ^ 2 := norm_sq_encode_le Z
      have h2 : ((n + 1 : ℕ) : ℝ) * ‖Z‖ ≤ R := by
        unfold R descentRadius
        have hcast : (((n + 1 : ℕ) : ℝ)) * ‖Z‖ ≤ (((n + 1 : ℕ) : ℝ)) * (2 * ‖A‖) :=
          mul_le_mul_of_nonneg_left hZ_norm (by positivity)
        linarith
      exact le_trans h1 (pow_le_pow_left₀ (by positivity) h2 2)
    have hinv := streamState_invariant A hη_nonneg (encode Z) (by rw [decode_encode]; exact hZ) T
    have hpot := hinv.2.2.2
    have hobjZ : objective A (encode Z) = ‖A - Z‖ := by
      unfold objective
      rw [decode_encode, norm_sub_rev]
    rw [hobjZ] at hpot
    have hTη2 : (T : ℝ) * η ^ 2 = R ^ 2 := by
      dsimp [η]
      rw [div_pow, Real.sq_sqrt hT_pos.le]
      field_simp [hT_pos.ne']
    have h2ηT : 2 * η * (T : ℝ) = 2 * R * Real.sqrt T := by
      dsimp [η]
      have hsq : Real.sqrt T * Real.sqrt T = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
      field_simp [hsqrt_pos.ne']
      nlinarith
    rw [h2ηT, hTη2] at hpot
    have hbound : 2 * R * Real.sqrt T * (objective A (streamState A η T).2 - ‖A - Z‖) ≤ 2 * R ^ 2 := by
      have hsq0 : 0 ≤ ‖(streamState A η T).1 - encode Z‖ ^ 2 := sq_nonneg _
      linarith
    have hdenom_pos : 0 < 2 * R * Real.sqrt T := by positivity
    have hdiv : objective A (streamState A η T).2 - ‖A - Z‖ ≤ (2 * R ^ 2) / (2 * R * Real.sqrt T) :=
      (le_div_iff₀' hdenom_pos).mpr hbound
    have hsimp : (2 * R ^ 2) / (2 * R * Real.sqrt T) = R / Real.sqrt T := by
      field_simp [hR_pos.ne', hsqrt_pos.ne']
    linarith

private lemma part3 (n : ℕ) (A : Mat (n + 1)) (hA : A.IsHermitian) (ε : ℝ) (hε : 0 < ε) :
    (streamApprox A (stepsFor A ε)).PosSemidef ∧ ∀ Z : Mat (n + 1), Z.PosSemidef →
      ‖A - streamApprox A (stepsFor A ε)‖ ≤ ‖A - Z‖ + ε := by
  set T := stepsFor A ε
  have hT_pos : 0 < T := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  obtain ⟨hpsd, hbound⟩ := part2 n A hA T hT_pos
  refine ⟨hpsd, fun Z hZ => le_trans (hbound Z hZ) ?_⟩
  have hR_nonneg : 0 ≤ descentRadius A := by
    unfold descentRadius
    positivity
  have hT_ge : (descentRadius A / ε) ^ 2 ≤ (T : ℝ) := by
    calc (descentRadius A / ε) ^ 2
        ≤ (⌈(descentRadius A / ε) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (T : ℝ) := Nat.cast_le.mpr (le_max_right 1 _)
  have hsqrt_ge : descentRadius A / ε ≤ Real.sqrt T := by
    calc descentRadius A / ε
        = Real.sqrt ((descentRadius A / ε) ^ 2) := (Real.sqrt_sq (div_nonneg hR_nonneg hε.le)).symm
      _ ≤ Real.sqrt T := Real.sqrt_le_sqrt hT_ge
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT_pos)
  have hdiv : descentRadius A / Real.sqrt T ≤ ε := by
    rw [div_le_iff₀ hsqrt_pos]
    have h1 : descentRadius A ≤ Real.sqrt T * ε := (div_le_iff₀ hε).mp hsqrt_ge
    linarith
  linarith

/-! ### Section 4: Exact 2 × 2 characterization (Part 4) -/

private lemma doubleHerm_isHermitian (a b : ℝ) (z : ℂ) : (doubleHerm a b z).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [doubleHerm, Matrix.conjTranspose_apply]

private lemma posSemidef_two_iff (X : Mat 2) :
    X.PosSemidef ↔ X.IsHermitian ∧ 0 ≤ (X 0 0).re ∧ 0 ≤ (X 1 1).re ∧
      ‖X 0 1‖ ^ 2 ≤ (X 0 0).re * (X 1 1).re := by
  constructor
  · intro hX
    have h00 : 0 ≤ X 0 0 := hX.diag_nonneg
    have h11 : 0 ≤ X 1 1 := hX.diag_nonneg
    have h00_re : 0 ≤ (X 0 0).re := (Complex.le_def.mp h00).1
    have h11_re : 0 ≤ (X 1 1).re := (Complex.le_def.mp h11).1
    have h00_im : (X 0 0).im = 0 := (Complex.le_def.mp h00).2.symm
    have h11_im : (X 1 1).im = 0 := (Complex.le_def.mp h11).2.symm
    have h10 : X 1 0 = star (X 0 1) := by
      have := congrFun (congrFun hX.isHermitian.eq 1) 0
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hdet : 0 ≤ X.det := hX.det_nonneg
    have hdet_re : 0 ≤ X.det.re := (Complex.le_def.mp hdet).1
    rw [Matrix.det_fin_two, h10] at hdet_re
    have hcalc : (X 0 0 * X 1 1 - X 0 1 * star (X 0 1)).re =
        (X 0 0).re * (X 1 1).re - ‖X 0 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.sub_re, Complex.mul_re, h00_im, h11_im]
    rw [hcalc] at hdet_re
    exact ⟨hX.isHermitian, h00_re, h11_re, by linarith⟩
  · rintro ⟨hH, h00, h11, hdet⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
    have h00_im : (X 0 0).im = 0 := by
      have := congrArg Complex.im (congrFun (congrFun hH.eq 0) 0)
      simp [Matrix.conjTranspose_apply] at this
      linarith
    have h11_im : (X 1 1).im = 0 := by
      have := congrArg Complex.im (congrFun (congrFun hH.eq 1) 1)
      simp [Matrix.conjTranspose_apply] at this
      linarith
    have h10 : X 1 0 = star (X 0 1) := by
      have := congrFun (congrFun hH.eq 1) 0
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hexpand : star v ⬝ᵥ X.mulVec v =
        star (v 0) * (X 0 0 * v 0 + X 0 1 * v 1) +
        star (v 1) * (star (X 0 1) * v 0 + X 1 1 * v 1) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]
    have him : (star v ⬝ᵥ X.mulVec v).im = 0 := by
      rw [hexpand]
      simp [Complex.add_im, Complex.mul_im, h00_im, h11_im]
      ring
    have hre_eq : (star v ⬝ᵥ X.mulVec v).re =
        (X 0 0).re * ‖v 0‖ ^ 2 + (X 1 1).re * ‖v 1‖ ^ 2 +
        2 * (star (v 0) * X 0 1 * v 1).re := by
      rw [hexpand, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      simp [Complex.add_re, Complex.mul_re, Complex.mul_im, h00_im, h11_im]
      ring
    have hcross : -(star (v 0) * X 0 1 * v 1).re ≤ ‖v 0‖ * ‖X 0 1‖ * ‖v 1‖ := by
      have h1 : -(star (v 0) * X 0 1 * v 1).re = (-(star (v 0) * X 0 1 * v 1)).re := by simp
      rw [h1]
      calc (-(star (v 0) * X 0 1 * v 1)).re
          ≤ ‖-(star (v 0) * X 0 1 * v 1)‖ := Complex.re_le_norm _
        _ = ‖v 0‖ * ‖X 0 1‖ * ‖v 1‖ := by simp
    have h2ab : 2 * (‖v 0‖ * ‖X 0 1‖ * ‖v 1‖) ≤
        (X 0 0).re * ‖v 0‖ ^ 2 + (X 1 1).re * ‖v 1‖ ^ 2 := by
      have hA_nn : 0 ≤ 2 * (‖v 0‖ * ‖X 0 1‖ * ‖v 1‖) := by positivity
      have hB_nn : 0 ≤ (X 0 0).re * ‖v 0‖ ^ 2 + (X 1 1).re * ‖v 1‖ ^ 2 := by positivity
      have hsq : (2 * (‖v 0‖ * ‖X 0 1‖ * ‖v 1‖)) ^ 2 ≤
          ((X 0 0).re * ‖v 0‖ ^ 2 + (X 1 1).re * ‖v 1‖ ^ 2) ^ 2 := by
        have hmul : 4 * ‖v 0‖ ^ 2 * ‖X 0 1‖ ^ 2 * ‖v 1‖ ^ 2 ≤
            4 * ‖v 0‖ ^ 2 * ((X 0 0).re * (X 1 1).re) * ‖v 1‖ ^ 2 := by
          have hnn : 0 ≤ 4 * ‖v 0‖ ^ 2 * ‖v 1‖ ^ 2 := by positivity
          nlinarith
        nlinarith [sq_nonneg ((X 0 0).re * ‖v 0‖ ^ 2 - (X 1 1).re * ‖v 1‖ ^ 2)]
      nlinarith
    have hre : 0 ≤ (star v ⬝ᵥ X.mulVec v).re := by
      rw [hre_eq]
      linarith
    exact Complex.le_def.mpr ⟨hre, him.symm⟩

private lemma part4 (a b : ℝ) (z : ℂ) (r : ℝ) :
    (∃ X : Mat 2, X.PosSemidef ∧ ‖X - doubleHerm a b z‖ ≤ r) ↔ radiusTwo a b ‖z‖ ≤ r := by
  set s := ‖z‖
  set d := max 0 (max (-a) (-b))
  have hd0 : 0 ≤ d := le_max_left _ _
  have hda : -a ≤ d := le_trans (le_max_left _ _) (le_max_right _ _)
  have hdb : -b ≤ d := le_trans (le_max_right _ _) (le_max_right _ _)
  constructor
  · rintro ⟨X, hX_psd, hX_norm⟩
    have hr0 : 0 ≤ r := le_trans (norm_nonneg _) hX_norm
    obtain ⟨hH, hx0, hy0, hdet⟩ := (posSemidef_two_iff X).mp hX_psd
    have h00_im : (X 0 0).im = 0 := by
      have := congrArg Complex.im (congrFun (congrFun hH.eq 0) 0)
      simp [Matrix.conjTranspose_apply] at this
      linarith
    have h11_im : (X 1 1).im = 0 := by
      have := congrArg Complex.im (congrFun (congrFun hH.eq 1) 1)
      simp [Matrix.conjTranspose_apply] at this
      linarith
    have h00_eq : X 0 0 = ((X 0 0).re : ℂ) := Complex.ext rfl h00_im
    have h11_eq : X 1 1 = ((X 1 1).re : ℂ) := Complex.ext rfl h11_im
    have h00_le : |(X 0 0).re - a| ≤ r := by
      have h1 : ‖(X - doubleHerm a b z) 0 0‖ ≤ r :=
        le_trans (Matrix.norm_entry_le_entrywise_sup_norm _) hX_norm
      rw [Matrix.sub_apply, h00_eq] at h1
      change ‖((X 0 0).re : ℂ) - (a : ℂ)‖ ≤ r at h1
      rwa [← Complex.ofReal_sub, Complex.norm_real] at h1
    have h11_le : |(X 1 1).re - b| ≤ r := by
      have h1 : ‖(X - doubleHerm a b z) 1 1‖ ≤ r :=
        le_trans (Matrix.norm_entry_le_entrywise_sup_norm _) hX_norm
      rw [Matrix.sub_apply, h11_eq] at h1
      change ‖((X 1 1).re : ℂ) - (b : ℂ)‖ ≤ r at h1
      rwa [← Complex.ofReal_sub, Complex.norm_real] at h1
    have h01_le : ‖X 0 1 - z‖ ≤ r := by
      have h1 : ‖(X - doubleHerm a b z) 0 1‖ ≤ r :=
        le_trans (Matrix.norm_entry_le_entrywise_sup_norm _) hX_norm
      simpa [doubleHerm] using h1
    have hxa : (X 0 0).re ≤ a + r := by linarith [(abs_le.mp h00_le).2]
    have hyb : (X 1 1).re ≤ b + r := by linarith [(abs_le.mp h11_le).2]
    have hd_le_r : d ≤ r := max_le hr0 (max_le (by linarith) (by linarith))
    unfold radiusTwo
    dsimp only
    split_ifs with hsd
    · exact hd_le_r
    · push Not at hsd
      refine max_le hd_le_r ?_
      have hden_pos : 0 < a + b + 2 * s := by linarith
      rw [div_le_iff₀ hden_pos]
      by_cases hsr : s ≤ r
      · nlinarith
      · push Not at hsr
        have hw_ge : s - r ≤ ‖X 0 1‖ := by
          have htri : ‖z‖ ≤ ‖X 0 1‖ + ‖z - X 0 1‖ := by
            have := norm_add_le (X 0 1) (z - X 0 1)
            simpa using this
          rw [norm_sub_rev] at htri
          linarith
        have hsq : (s - r) ^ 2 ≤ ‖X 0 1‖ ^ 2 :=
          pow_le_pow_left₀ (by linarith) hw_ge 2
        have hprod : (X 0 0).re * (X 1 1).re ≤ (a + r) * (b + r) :=
          mul_le_mul hxa hyb hy0 (by linarith)
        nlinarith
  · intro hrad
    have hd_le_r : d ≤ r := by
      unfold radiusTwo at hrad
      dsimp only at hrad
      split_ifs at hrad
      · exact hrad
      · exact le_trans (le_max_left _ _) hrad
    have hr0 : 0 ≤ r := le_trans hd0 hd_le_r
    have har0 : 0 ≤ a + r := by linarith
    have hbr0 : 0 ≤ b + r := by linarith
    let w : ℂ := if s ≤ r then 0 else ((s - r : ℝ) : ℂ) * phase z
    let X : Mat 2 := doubleHerm (a + r) (b + r) w
    have hw_sub : ‖w - z‖ ≤ r := by
      dsimp only [w]
      split_ifs with hsr
      · simpa [s] using hsr
      · push Not at hsr
        have hz_ne : z ≠ 0 := by
          intro h0
          have hs0 : s = 0 := by simp [s, h0]
          linarith
        have hdiff : ((s - r : ℝ) : ℂ) * phase z - z = ((-r : ℝ) : ℂ) * phase z := by
          have hz_eq : z = (s : ℂ) * phase z := by
            simpa [s, Complex.real_smul] using (norm_smul_phase z).symm
          conv_lhs => rhs; rw [hz_eq]
          push_cast
          ring
        rw [hdiff, norm_mul, norm_phase_of_ne_zero hz_ne, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_neg, abs_of_nonneg hr0]
    have hw_sq : ‖w‖ ^ 2 ≤ (a + r) * (b + r) := by
      dsimp only [w]
      split_ifs with hsr
      · simp
        exact mul_nonneg har0 hbr0
      · push Not at hsr
        have hz_ne : z ≠ 0 := by
          intro h0
          have hs0 : s = 0 := by simp [s, h0]
          linarith
        have hw_norm : ‖((s - r : ℝ) : ℂ) * phase z‖ = s - r := by
          rw [norm_mul, norm_phase_of_ne_zero hz_ne, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]
        rw [hw_norm]
        have hsd : d < s := lt_of_le_of_lt hd_le_r hsr
        have hfrac : (s ^ 2 - a * b) / (a + b + 2 * s) ≤ r := by
          unfold radiusTwo at hrad
          dsimp only at hrad
          rw [if_neg (not_le_of_gt hsd)] at hrad
          exact le_trans (le_max_right _ _) hrad
        have hden_pos : 0 < a + b + 2 * s := by linarith
        have hmul : s ^ 2 - a * b ≤ r * (a + b + 2 * s) := (div_le_iff₀ hden_pos).mp hfrac
        nlinarith
    refine ⟨X, ?_, ?_⟩
    · rw [posSemidef_two_iff]
      refine ⟨doubleHerm_isHermitian _ _ _, ?_, ?_, ?_⟩
      · simpa [X, doubleHerm] using har0
      · simpa [X, doubleHerm] using hbr0
      · simpa [X, doubleHerm] using hw_sq
    · rw [Matrix.norm_le_iff hr0]
      intro i j
      fin_cases i <;> fin_cases j
      · simp [X, doubleHerm, Complex.norm_real, abs_of_nonneg hr0]
      · simpa [X, doubleHerm] using hw_sub
      · change ‖star w - star z‖ ≤ r
        rw [← star_sub, norm_star]
        exact hw_sub
      · simp [X, doubleHerm, Complex.norm_real, abs_of_nonneg hr0]

end MO359363Proof

theorem OMA.solution : type_of% @OMA.S_mo_359363.main :=
  ⟨MO359363Proof.part1, MO359363Proof.part2, MO359363Proof.part3, MO359363Proof.part4⟩
