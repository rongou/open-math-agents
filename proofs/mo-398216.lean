import OMAStatements.S_mo_398216
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.WLOG
import Mathlib.Topology.Instances.Matrix

open MeasureTheory Set Matrix
open scoped ENNReal Topology

namespace OMA.S_mo_398216

private abbrev Entries (q : ℕ) := BlockEntries q → ℝ

private abbrev Mat (q : ℕ) := Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ

private def identityEntries (q : ℕ) : Entries q :=
  fun i => (1 : Matrix (Fin q) (Fin q) ℝ) i.1.1 i.1.2

private lemma symmetricBlock_identity (q : ℕ) :
    symmetricBlock (identityEntries q) = 1 := by
  ext i j
  by_cases h : i ≤ j
  · simp [symmetricBlock, h, identityEntries]
  · have hne : i ≠ j := fun he => h (he.le)
    simp [symmetricBlock, h, identityEntries, Matrix.one_apply_ne hne,
      Matrix.one_apply_ne hne.symm]

private lemma symmetricBlock_hermitian {q : ℕ} (c : Entries q) :
    (symmetricBlock c).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [symmetricBlock, hij.le, not_le.mpr hij]
  · rfl
  · simp [symmetricBlock, hji.le, not_le.mpr hji]

private lemma continuous_symmetricBlock (q : ℕ) :
    Continuous (symmetricBlock (q := q)) := by
  apply continuous_matrix
  intro i j
  by_cases h : i ≤ j
  · simpa [symmetricBlock, h] using
      (continuous_apply (⟨(i, j), h⟩ : BlockEntries q) :
        Continuous fun c : Entries q => c ⟨(i, j), h⟩)
  · simpa [symmetricBlock, h] using
      (continuous_apply (⟨(j, i), le_of_not_ge h⟩ : BlockEntries q) :
        Continuous fun c : Entries q => c ⟨(j, i), le_of_not_ge h⟩)

/-- Compactness gives a single neighborhood that works for all unit vectors. -/
private lemma eventually_posDef {q : ℕ} :
    ∀ᶠ c in 𝓝 (identityEntries q), (symmetricBlock c).PosDef := by
  let sphere := Metric.sphere (0 : Fin q → ℝ) 1
  let positive : Set (Entries q × (Fin q → ℝ)) :=
    { z | 0 < z.2 ⬝ᵥ (symmetricBlock z.1 *ᵥ z.2) }
  have hopen : IsOpen positive := by
    have hcont : Continuous fun z : Entries q × (Fin q → ℝ) =>
        z.2 ⬝ᵥ (symmetricBlock z.1 *ᵥ z.2) :=
      continuous_snd.dotProduct
        (((continuous_symmetricBlock q).comp continuous_fst).matrix_mulVec continuous_snd)
    exact isOpen_lt continuous_const hcont
  have hcenter : {identityEntries q} ×ˢ sphere ⊆ positive := by
    rintro ⟨c, x⟩ ⟨hc, hx⟩
    change c = identityEntries q at hc
    subst c
    have hx₀ : x ≠ 0 := by
      intro he
      subst x
      simp [sphere] at hx
    change 0 < x ⬝ᵥ (symmetricBlock (identityEntries q) *ᵥ x)
    rw [symmetricBlock_identity]
    simpa only [star_trivial] using
      (Matrix.PosDef.one : (1 : Matrix (Fin q) (Fin q) ℝ).PosDef).dotProduct_mulVec_pos hx₀
  obtain ⟨U, T, hU, _, hc, hT, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) hopen hcenter
  filter_upwards [hU.mem_nhds (hc rfl)] with c hc'
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (symmetricBlock_hermitian c)
  intro x hx
  let r : ℝ := ‖x‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hx)
  have hxs : r • x ∈ sphere := by
    change dist (r • x) 0 = 1
    rw [dist_zero_right, norm_smul_of_nonneg hr.le, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hpos : 0 < (r • x) ⬝ᵥ (symmetricBlock c *ᵥ (r • x)) :=
    hprod (a := (c, r • x)) ⟨hc', hT hxs⟩
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at hpos
  simp only [star_trivial]
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hpos hr.le) hr.le

private noncomputable def shiftEntries {q : ℕ} (a : ℝ) (b : Fin q → ℝ) : Entries q :=
  fun i => b i.1.1 * b i.1.2 / a

private noncomputable def lower {q : ℕ} (a : ℝ) (b : Fin q → ℝ) : Mat q :=
  fromBlocks 1 0 (Matrix.of fun i _ => b i / a) 1

private def blocks {q : ℕ} (a : ℝ) (S : Matrix (Fin q) (Fin q) ℝ) : Mat q :=
  fromBlocks (a • (1 : Matrix Unit Unit ℝ)) 0 0 S

private lemma det_lower {q : ℕ} (a : ℝ) (b : Fin q → ℝ) :
    (lower a b).det = 1 := by
  rw [lower, det_fromBlocks_zero₁₂, det_one, det_one, one_mul]

private lemma lower_isUnit {q : ℕ} (a : ℝ) (b : Fin q → ℝ) :
    IsUnit (lower a b) := by
  apply (isUnit_iff_isUnit_det _).mpr
  simp only [det_lower, isUnit_one]

/-- Translation by the outer product of the fixed row gives the Schur complement. -/
private lemma scale_factorization {q : ℕ} {a : ℝ} (ha : a ≠ 0) (b : Fin q → ℝ)
    (c : Entries q) (t : ℝ) :
    scaleMatrix a b (shiftEntries a b + t • c) =
      lower a b * blocks a (t • symmetricBlock c) * (lower a b)ᵀ := by
  unfold scaleMatrix lower blocks
  rw [fromBlocks_transpose, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
    transpose_zero, transpose_one]
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, Matrix.mul_one, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simp [Subsingleton.elim i j]
  · ext i j
    simp [Matrix.mul_apply, Matrix.transpose_apply, ha, mul_comm a]
  · ext i j
    simp [Matrix.mul_apply, ha]
  · ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, Fintype.sum_unique, Matrix.one_apply, if_true, mul_one]
    by_cases h : i ≤ j
    · simp [symmetricBlock, h, shiftEntries, ha]
      ring
    · simp [symmetricBlock, h, shiftEntries, ha]
      ring

private lemma blocks_posDef {q : ℕ} {a : ℝ} (ha : 0 < a)
    {S : Matrix (Fin q) (Fin q) ℝ} (hS : S.PosDef) :
    (blocks a S).PosDef := by
  have hA : (a • (1 : Matrix Unit Unit ℝ)).PosDef := Matrix.PosDef.one.smul ha
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · rw [blocks, isHermitian_fromBlocks_iff]
    exact ⟨hA.isHermitian, by simp, by simp, hS.isHermitian⟩
  · intro x hx
    let A := a • (1 : Matrix Unit Unit ℝ)
    let u := x ∘ Sum.inl
    let v := x ∘ Sum.inr
    have hsplit : x = Sum.elim u v := (Sum.elim_comp_inl_inr x).symm
    have hquad : star x ⬝ᵥ (blocks a S *ᵥ x) =
        (star u ⬝ᵥ (A *ᵥ u)) + (star v ⬝ᵥ (S *ᵥ v)) := by
      simp only [blocks, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, ← show A =
        a • (1 : Matrix Unit Unit ℝ) from rfl, ← show u = x ∘ Sum.inl from rfl,
        ← show v = x ∘ Sum.inr from rfl]
      rw [show star x = Sum.elim (star u) (star v) by rw [hsplit, Function.star_sumElim]]
      exact sumElim_dotProduct_sumElim _ _ _ _
    rw [hquad]
    by_cases hu : u = 0
    · have hv : v ≠ 0 := by
        intro hv
        apply hx
        rw [hsplit, hu, hv]
        funext i
        cases i <;> rfl
      simpa [hu] using hS.dotProduct_mulVec_pos hv
    · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hu)
        (hS.posSemidef.dotProduct_mulVec_nonneg v)

private lemma det_scale_factorization {q : ℕ} {a : ℝ} (ha : a ≠ 0) (b : Fin q → ℝ)
    (y : Entries q) (t : ℝ) :
    (scaleMatrix a b (shiftEntries a b + t • y)).det =
      a * t ^ q * (symmetricBlock y).det := by
  rw [scale_factorization ha, det_mul, det_mul, det_transpose]
  rw [det_lower, one_mul, mul_one, blocks, det_fromBlocks_zero₂₁]
  simp [mul_assoc]

private def tailBlock {q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ) : Mat q :=
  fromBlocks 0 0 0 S

private lemma blocks_inv {q : ℕ} {a t : ℝ} (ha : a ≠ 0) (ht : t ≠ 0)
    {S : Matrix (Fin q) (Fin q) ℝ} (hS : S.PosDef) :
    (blocks a (t • S))⁻¹ = blocks a⁻¹ 0 + t⁻¹ • tailBlock S⁻¹ := by
  apply inv_eq_right_inv
  unfold blocks tailBlock
  rw [fromBlocks_smul, fromBlocks_add]
  simp only [smul_zero, add_zero, zero_add]
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [← fromBlocks_one, fromBlocks_inj]
  simp [smul_smul, inv_mul_cancel₀ ha, inv_mul_cancel₀ ht,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS.isUnit)]

private noncomputable def traceConstant {q : ℕ} (a : ℝ) (b : Fin q → ℝ) (W : Mat q) :
    ℝ :=
  Matrix.trace ((lower a b)ᵀ⁻¹ * blocks a⁻¹ 0 * (lower a b)⁻¹ * W)

private noncomputable def traceTail {q : ℕ} (a : ℝ) (b : Fin q → ℝ) (W : Mat q)
    (y : Entries q) : ℝ :=
  Matrix.trace ((lower a b)ᵀ⁻¹ * tailBlock (symmetricBlock y)⁻¹ * (lower a b)⁻¹ * W)

private lemma trace_scale_factorization {q : ℕ} {a t : ℝ} (ha : a ≠ 0) (ht : t ≠ 0)
    (b : Fin q → ℝ) (W : Mat q) {y : Entries q} (hy : (symmetricBlock y).PosDef) :
    Matrix.trace ((scaleMatrix a b (shiftEntries a b + t • y))⁻¹ * W) =
      traceConstant a b W + t⁻¹ * traceTail a b W y := by
  rw [scale_factorization ha, Matrix.mul_inv_rev, Matrix.mul_inv_rev, blocks_inv ha ht hy]
  simp [Matrix.mul_add, Matrix.add_mul, trace_add, trace_smul, traceConstant, traceTail, mul_assoc]

private lemma continuousAt_traceTail {q : ℕ} (a : ℝ) (b : Fin q → ℝ) (W : Mat q) :
    ContinuousAt (traceTail a b W) (identityEntries q) := by
  have hi : ContinuousAt Inv.inv (symmetricBlock (identityEntries q)) := by
    apply continuousAt_matrix_inv
    rw [symmetricBlock_identity, Matrix.det_one]
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext fun x => Ring.inverse_eq_inv x]
    exact continuousAt_inv₀ one_ne_zero
  have ht : Continuous fun S : Matrix (Fin q) (Fin q) ℝ => tailBlock S := by
    apply continuous_matrix
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · change Continuous (fun S : Matrix (Fin q) (Fin q) ℝ => S i j)
      exact (continuous_apply (A := fun _ : Fin q => ℝ) j).comp
        (continuous_apply i)
  have h : ContinuousAt (fun y => tailBlock (symmetricBlock y)⁻¹) (identityEntries q) :=
    ht.continuousAt.comp (hi.comp (continuous_symmetricBlock q).continuousAt)
  have htrace : Continuous (fun M : Mat q => M.trace) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
  exact htrace.continuousAt.comp
    (((continuousAt_const.mul h).mul continuousAt_const).mul continuousAt_const)

private lemma det_positive {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : 0 < A.det := by
  let segment (t : ℝ) := t • A + (1 - t) • (1 : Matrix ι ι ℝ)
  let f (t : ℝ) := (segment t).det
  have hc : Continuous f :=
    ((continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const)).matrix_det
  have h0 : f 0 = 1 := by simp [f, segment]
  have h1 : f 1 = A.det := by simp [f, segment]
  by_contra! hn
  have hzero : (0 : ℝ) ∈ Icc (f 1) (f 0) := by simp [h0, h1, hn]
  obtain ⟨t, ht, hz⟩ :=
    (intermediate_value_Icc' zero_le_one hc.continuousOn) hzero
  have hseg : (segment t).PosDef := by
    by_cases he : t = 0
    · simpa [segment, he] using (Matrix.PosDef.one : (1 : Matrix ι ι ℝ).PosDef)
    · exact (hA.smul (lt_of_le_of_ne ht.1 (Ne.symm he))).add_posSemidef
        (Matrix.PosSemidef.one.smul (sub_nonneg.mpr ht.2))
  exact ((isUnit_iff_isUnit_det _).mp hseg.isUnit).ne_zero hz

private noncomputable abbrev realLebesgue : Measure ℝ :=
  StieltjesFunction.id.measure

private lemma realLebesgue_Ioc (a b : ℝ) :
    realLebesgue (Ioc a b) = ENNReal.ofReal (b - a) := by
  simp [realLebesgue, StieltjesFunction.measure_Ioc]

private lemma realLebesgue_Ico (a b : ℝ) :
    realLebesgue (Ico a b) = ENNReal.ofReal (b - a) := by
  simp [realLebesgue, StieltjesFunction.measure_Ico]

private lemma lintegral_lt_top_of_geometric_cover {μ : Measure ℝ}
    (f : ℝ → ℝ≥0∞) {s : Set ℝ} (pieces : ℕ → Set ℝ) (hcover : s ⊆ ⋃ k, pieces k)
    {C r : ℝ≥0∞} (hC : C ≠ ∞) (hr : r < 1)
    (hpieces : ∀ k, (∫⁻ x in pieces k, f x ∂μ) ≤ C * r ^ k) :
    (∫⁻ x in s, f x ∂μ) < ∞ := by
  calc
    _ ≤ ∫⁻ x in ⋃ k, pieces k, f x ∂μ :=
      lintegral_mono' (Measure.restrict_mono_set μ hcover) le_rfl
    _ ≤ ∑' k, ∫⁻ x in pieces k, f x ∂μ := lintegral_iUnion_le pieces f
    _ ≤ ∑' k : ℕ, C * r ^ k := ENNReal.tsum_le_tsum hpieces
    _ < ∞ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      exact ENNReal.mul_lt_top hC.lt_top
        (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hr).ne').lt_top

/-- On each dyadic interval near zero, use the upper endpoint for x^z and the lower
endpoint for the denominator in x^z / x. -/
private lemma gamma_near_zero_lt_top {z : ℝ} (hz : 0 < z) :
    (∫⁻ x in Ioc (0 : ℝ) 1, gammaIntegrand z x ∂realLebesgue) < ∞ := by
  let r : ℝ := 1 / 2
  have hr₀ : 0 < r := by norm_num [r]
  have hr₁ : r < 1 := by norm_num [r]
  let pieces (k : ℕ) := Ioc (r ^ (k + 1)) (r ^ k)
  have hcover : Ioc (0 : ℝ) 1 ⊆ ⋃ k, pieces k := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_nat_pow_near_of_lt_one hx.1 hx.2 hr₀ hr₁
    exact mem_iUnion.mpr ⟨k, hk⟩
  have hrate : ENNReal.ofReal (r ^ z) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (Real.rpow_lt_one hr₀.le hr₁ hz)
  apply lintegral_lt_top_of_geometric_cover _ pieces hcover ENNReal.ofReal_ne_top hrate
  intro k
  let t : ℝ := r ^ k
  have ht : 0 < t := pow_pos hr₀ _
  have hstep : r ^ (k + 1) = t / 2 := by simp [t, r, pow_succ, div_eq_mul_inv]
  have hwidth : realLebesgue (pieces k) ≤ ENNReal.ofReal t := by
    change realLebesgue (Ioc (r ^ (k + 1)) (r ^ k)) ≤ _
    rw [realLebesgue_Ioc, hstep]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hpoint (x : ℝ) (hx : x ∈ pieces k) :
      gammaIntegrand z x ≤ ENNReal.ofReal (t ^ z / (t / 2)) := by
    have hx₁ : x ≤ t := hx.2
    have hx₂ : t / 2 < x := hstep ▸ hx.1
    have hx₀ : 0 < x := lt_trans (by positivity) hx₂
    unfold gammaIntegrand
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_sub_one hx₀.ne']
    have hexp : Real.exp (-x) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      x ^ z / x * Real.exp (-x) ≤ x ^ z / x * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ _ := by
        rw [mul_one]
        exact div_le_div₀ (Real.rpow_nonneg ht.le _) (Real.rpow_le_rpow hx₀.le hx₁ hz.le)
          (by positivity) hx₂.le
  have htpow : t ^ z = (r ^ z) ^ k := by
    dsimp [t]
    rw [← Real.rpow_natCast_mul hr₀.le, mul_comm (k : ℝ), Real.rpow_mul_natCast hr₀.le]
  calc
    (∫⁻ x in pieces k, gammaIntegrand z x ∂realLebesgue) ≤
        ∫⁻ _ in pieces k, ENNReal.ofReal (t ^ z / (t / 2)) ∂realLebesgue :=
      setLIntegral_mono' measurableSet_Ioc hpoint
    _ ≤ ENNReal.ofReal (t ^ z / (t / 2)) * ENNReal.ofReal t := by
      rw [setLIntegral_const]
      exact mul_le_mul_of_nonneg_left hwidth zero_le
    _ = ENNReal.ofReal (2 : ℝ) * ENNReal.ofReal (r ^ z) ^ k := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ t ^ z / (t / 2)),
        ← ENNReal.ofReal_pow (Real.rpow_nonneg hr₀.le z),
        ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ← htpow]
      congr 1
      field_simp

/-- The exponential bounds the numerator of x^(z+1) exp(-x) / x^2 uniformly. -/
private lemma gamma_tail_lt_top (z : ℝ) :
    (∫⁻ x in Ioi (1 : ℝ), gammaIntegrand z x ∂realLebesgue) < ∞ := by
  let pieces (k : ℕ) := Ico ((2 : ℝ) ^ k) (2 ^ (k + 1))
  have hcover : Ioi (1 : ℝ) ⊆ ⋃ k, pieces k := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_nat_pow_near hx.le (show (1 : ℝ) < 2 by norm_num)
    exact mem_iUnion.mpr ⟨k, hk⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (z + 1)
  let F : ℝ := m.factorial
  have hF : 0 < F := by
    dsimp [F]
    exact_mod_cast Nat.factorial_pos m
  have hrate : ENNReal.ofReal ((2 : ℝ)⁻¹) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  apply lintegral_lt_top_of_geometric_cover _ pieces hcover ENNReal.ofReal_ne_top hrate
  intro k
  let t : ℝ := (2 : ℝ) ^ k
  have ht₁ : 1 ≤ t := one_le_pow₀ (by norm_num)
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one ht₁
  have hwidth : realLebesgue (pieces k) = ENNReal.ofReal t := by
    change realLebesgue (Ico ((2 : ℝ) ^ k) (2 ^ (k + 1))) = _
    rw [realLebesgue_Ico, pow_succ]
    change ENNReal.ofReal (t * 2 - t) = _
    congr 1
    ring
  have hpoint (x : ℝ) (hx : x ∈ pieces k) :
      gammaIntegrand z x ≤ ENNReal.ofReal (F / t ^ 2) := by
    have hxt : t ≤ x := hx.1
    have hx₁ : 1 ≤ x := ht₁.trans hxt
    have hx₀ : 0 < x := ht.trans_le hxt
    have hpow : x ^ (z + 1) ≤ x ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx₁ hm.le
    have hfac : x ^ m ≤ Real.exp x * F :=
      (div_le_iff₀ hF).mp (Real.pow_div_factorial_le_exp x hx₀.le m)
    have hnum : x ^ (z + 1) * Real.exp (-x) ≤ F := by
      calc
        _ ≤ (Real.exp x * F) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right (hpow.trans hfac) (Real.exp_pos _).le
        _ = F := by
          rw [Real.exp_neg]
          field_simp [(Real.exp_pos x).ne']
    unfold gammaIntegrand
    apply ENNReal.ofReal_le_ofReal
    rw [show z - 1 = z + 1 - (2 : ℝ) by ring, Real.rpow_sub hx₀, Real.rpow_two,
      div_mul_eq_mul_div]
    exact div_le_div₀ hF.le hnum (by positivity) (pow_le_pow_left₀ ht.le hxt _)
  calc
    (∫⁻ x in pieces k, gammaIntegrand z x ∂realLebesgue) ≤
        ∫⁻ _ in pieces k, ENNReal.ofReal (F / t ^ 2) ∂realLebesgue :=
      setLIntegral_mono' measurableSet_Ico hpoint
    _ = ENNReal.ofReal (F / t ^ 2) * ENNReal.ofReal t := by
      rw [setLIntegral_const, hwidth]
    _ = ENNReal.ofReal F * ENNReal.ofReal ((2 : ℝ)⁻¹) ^ k := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ F / t ^ 2),
        ← ENNReal.ofReal_pow (by norm_num : 0 ≤ (2 : ℝ)⁻¹),
        ← ENNReal.ofReal_mul hF.le]
      congr 1
      rw [inv_pow]
      change F / t ^ 2 * t = F * t⁻¹
      field_simp

private lemma eulerGamma_positive {z : ℝ} (hz : 0 < z) : 0 < eulerGamma z := by
  have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun _ hx => zero_lt_one.trans hx.1
  have hpos : 0 < ∫⁻ x in Ioi (0 : ℝ), gammaIntegrand z x ∂realLebesgue := by
    let K : ℝ := (1 / 2) * Real.exp (-2)
    have hK : 0 < K := by dsimp [K]; positivity
    calc
      0 < ENNReal.ofReal K := ENNReal.ofReal_pos.mpr hK
      _ = ∫⁻ _ in Ioc (1 : ℝ) 2, ENNReal.ofReal K ∂realLebesgue := by
        rw [setLIntegral_const, realLebesgue_Ioc]
        norm_num
      _ ≤ ∫⁻ x in Ioc (1 : ℝ) 2, gammaIntegrand z x ∂realLebesgue := by
        apply setLIntegral_mono' measurableSet_Ioc
        intro x hx
        have hx₀ : 0 < x := zero_lt_one.trans hx.1
        have hpow : 1 ≤ x ^ z := by
          rw [← Real.one_rpow z]
          exact Real.rpow_le_rpow zero_le_one hx.1.le hz.le
        unfold gammaIntegrand K
        apply ENNReal.ofReal_le_ofReal
        rw [Real.rpow_sub_one hx₀.ne']
        exact mul_le_mul
          (div_le_div₀ (by positivity) hpow hx₀ hx.2)
          (Real.exp_le_exp.mpr (neg_le_neg hx.2)) (by positivity) (by positivity)
      _ ≤ _ := lintegral_mono' (Measure.restrict_mono_set realLebesgue hsub) le_rfl
  have hfin : (∫⁻ x in Ioi (0 : ℝ), gammaIntegrand z x ∂realLebesgue) < ∞ := by
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
      ext x
      change 0 < x ↔ (0 < x ∧ x ≤ 1) ∨ 1 < x
      constructor
      · intro hx
        by_cases h : x ≤ 1
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr (lt_of_not_ge h)
      · rintro (h | h)
        · exact h.1
        · exact zero_lt_one.trans h
    rw [hsplit]
    exact lt_of_le_of_lt (lintegral_union_le _ _ _)
      (ENNReal.add_lt_top.mpr ⟨gamma_near_zero_lt_top hz, gamma_tail_lt_top z⟩)
  exact ENNReal.toReal_pos hpos.ne' hfin.ne

private lemma densityFactor_positive {q : ℕ} {n : ℝ} {W : Mat q}
    (hn : (q : ℝ) < n) (hW : W.PosDef) : 0 < densityFactor n W := by
  unfold densityFactor multiGamma
  apply div_pos (Real.rpow_pos_of_pos (det_positive hW) _)
  apply mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
  apply mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
  apply Finset.prod_pos
  intro i _
  apply eulerGamma_positive
  have h : (i.val : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  linarith

private lemma neighborhood_bounds {q : ℕ} (a : ℝ) (b : Fin q → ℝ) (W : Mat q) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 4 ∧
      ∀ y : Entries q, dist y (identityEntries q) < ε →
        (symmetricBlock y).PosDef ∧ (symmetricBlock y).det < 2 ∧
          |traceTail a b W y| < |traceTail a b W (identityEntries q)| + 1 := by
  have hdet : ∀ᶠ y in 𝓝 (identityEntries q), (symmetricBlock y).det < 2 := by
    exact (continuous_symmetricBlock q).matrix_det.continuousAt.eventually_lt
      continuousAt_const (by simp [symmetricBlock_identity])
  have htrace : ∀ᶠ y in 𝓝 (identityEntries q),
      |traceTail a b W y| < |traceTail a b W (identityEntries q)| + 1 := by
    exact (continuousAt_traceTail a b W).abs.eventually_lt continuousAt_const (by linarith)
  have hmem : {y : Entries q | (symmetricBlock y).PosDef ∧
      (symmetricBlock y).det < 2 ∧
      |traceTail a b W y| < |traceTail a b W (identityEntries q)| + 1} ∈
        𝓝 (identityEntries q) := eventually_posDef.and (hdet.and htrace)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨min r (1 / 8), lt_min hr (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
  intro y hy
  exact hball (lt_of_lt_of_le hy (min_le_left _ _))

private lemma density_lower_bound {q : ℕ} {n a t : ℝ} {W : Mat q}
    (hn : (q : ℝ) < n) (ha : 0 < a) (hW : W.PosDef) (ht : 1 ≤ t)
    (b : Fin q → ℝ) {y : Entries q} (hy : (symmetricBlock y).PosDef)
    (hd : (symmetricBlock y).det < 2)
    (htr : |traceTail a b W y| < |traceTail a b W (identityEntries q)| + 1) :
    let V := scaleMatrix a b (shiftEntries a b + t • y)
    let B := traceConstant a b W + (|traceTail a b W (identityEntries q)| + 1)
    V.PosDef ∧
      (densityFactor n W * Real.exp (-B / 2) / (2 * a)) / t ^ q ≤ density n W V := by
  dsimp only
  have ht₀ : 0 < t := by linarith
  have hV : (scaleMatrix a b (shiftEntries a b + t • y)).PosDef := by
    rw [scale_factorization ha.ne']
    have hL := (lower_isUnit a b).posDef_star_right_conjugate_iff
      (x := blocks a (t • symmetricBlock y))
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hL.mpr (blocks_posDef ha (hy.smul ht₀))
  refine ⟨hV, ?_⟩
  rw [density, trace_scale_factorization ha.ne' ht₀.ne' b W hy,
    det_scale_factorization ha.ne', div_div]
  have htail : t⁻¹ * traceTail a b W y ≤
      |traceTail a b W (identityEntries q)| + 1 := by
    calc
      t⁻¹ * traceTail a b W y ≤ t⁻¹ * |traceTail a b W y| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.mpr ht₀.le)
      _ ≤ 1 * |traceTail a b W y| :=
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ ht) (abs_nonneg _)
      _ ≤ _ := by simpa using htr.le
  have hexp : Real.exp (-(traceConstant a b W + (|traceTail a b W (identityEntries q)| + 1)) /
      2) ≤ Real.exp (-(traceConstant a b W + t⁻¹ * traceTail a b W y) / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  apply div_le_div₀
  · exact mul_nonneg (densityFactor_positive hn hW).le (Real.exp_pos _).le
  · exact mul_le_mul_of_nonneg_left hexp (densityFactor_positive hn hW).le
  · exact det_scale_factorization ha.ne' b y t ▸ det_positive hV
  · calc
      a * t ^ q * (symmetricBlock y).det ≤ a * t ^ q * 2 :=
        mul_le_mul_of_nonneg_left hd.le (by positivity)
      _ = (2 * a) * t ^ q := by ring

private lemma disjoint_boxes {q : ℕ} (hq : 0 < q) (shift : Entries q) {ε : ℝ}
    (hε : ε < 1 / 4) :
    Pairwise fun i j : ℕ =>
      Disjoint
        (Set.pi Set.univ fun k => Ioo
          (shift k + (2 : ℝ) ^ i * (identityEntries q k - ε))
          (shift k + (2 : ℝ) ^ i * (identityEntries q k + ε)))
        (Set.pi Set.univ fun k => Ioo
          (shift k + (2 : ℝ) ^ j * (identityEntries q k - ε))
          (shift k + (2 : ℝ) ^ j * (identityEntries q k + ε))) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this (i := j) (j := i) hij.symm (by omega)).symm
  let u : Fin q := ⟨0, hq⟩
  let k : BlockEntries q := ⟨(u, u), le_rfl⟩
  have hk : identityEntries q k = 1 := by simp [identityEntries, k]
  rw [Set.disjoint_left]
  intro c hi hj
  have hi' := (hi k (Set.mem_univ k)).2
  have hj' := (hj k (Set.mem_univ k)).1
  rw [hk] at hi' hj'
  have hp : (2 : ℝ) ^ (i + 1) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
  have hgap : (2 : ℝ) ^ i * (1 + ε) ≤ 2 ^ j * (1 - ε) := by
    calc
      (2 : ℝ) ^ i * (1 + ε) ≤ 2 ^ i * (2 * (1 - ε)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 ^ (i + 1) * (1 - ε) := by rw [pow_succ, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (by linarith)
  linarith

/-- Dilating all independent entries gives volume proportional to t^d, with d at least q. -/
private lemma integral_of_boxes {q : ℕ} (hq : 0 < q) {ε K : ℝ} (hε₀ : 0 < ε)
    (hε : ε < 1 / 4) (hK : 0 < K) (shift : Entries q)
    (f : Entries q → ℝ≥0∞)
    (hbound : ∀ (t : ℝ), 1 ≤ t → ∀ y : Entries q,
      dist y (identityEntries q) < ε →
        ENNReal.ofReal (K / t ^ q) ≤ f (shift + t • y)) :
    (∫⁻ c, f c ∂blockLebesgue q) = ∞ := by
  let t (i : ℕ) : ℝ := 2 ^ i
  let box (i : ℕ) : Set (Entries q) := Set.pi Set.univ fun k =>
    Ioo (shift k + t i * (identityEntries q k - ε))
      (shift k + t i * (identityEntries q k + ε))
  let d := Fintype.card (BlockEntries q)
  have hd : q ≤ d := by
    simpa [d] using Fintype.card_le_of_injective
      (fun j : Fin q => (⟨(j, j), le_rfl⟩ : BlockEntries q))
      (fun _ _ h => congrArg (fun x : BlockEntries q => x.val.1) h)
  have htm (i : ℕ) : 1 ≤ t i := one_le_pow₀ (by norm_num)
  have htp (i : ℕ) : 0 < t i := lt_of_lt_of_le (by norm_num) (htm i)
  have hm (i : ℕ) : MeasurableSet (box i) :=
    MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ioo
  have hdis : Pairwise (fun i j => Disjoint (box i) (box j)) :=
    disjoint_boxes hq shift hε
  have hvol (i : ℕ) : blockLebesgue q (box i) = ENNReal.ofReal ((2 * ε * t i) ^ d) := by
    unfold blockLebesgue box
    rw [Measure.pi_pi]
    simp only [StieltjesFunction.measure_Ioo, StieltjesFunction.id_leftLim,
      StieltjesFunction.id_apply, id_eq]
    have hlen (k : BlockEntries q) : shift k + t i * (identityEntries q k + ε) -
        (shift k + t i * (identityEntries q k - ε)) = 2 * ε * t i := by ring
    simp_rw [hlen, Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow (by positivity :
      0 ≤ 2 * ε * t i)]
    rfl
  have hpw (i : ℕ) (c : Entries q) (hc : c ∈ box i) :
      ENNReal.ofReal (K / (t i) ^ q) ≤ f c := by
    let y : Entries q := (t i)⁻¹ • (c - shift)
    have hcoord (k : BlockEntries q) : y k = (c k - shift k) / t i := by
      simp [y, div_eq_mul_inv, mul_comm]
    have hdist : dist y (identityEntries q) < ε := by
      rw [dist_pi_lt_iff hε₀]
      intro k
      rw [Real.dist_eq, abs_lt, hcoord]
      have hc' := hc k (Set.mem_univ k)
      change shift k + t i * (identityEntries q k - ε) < c k ∧
        c k < shift k + t i * (identityEntries q k + ε) at hc'
      constructor
      · have hh : identityEntries q k - ε < (c k - shift k) / t i :=
          (lt_div_iff₀ (htp i)).2 (by linarith)
        linarith
      · have hh : (c k - shift k) / t i < identityEntries q k + ε :=
          (div_lt_iff₀ (htp i)).2 (by linarith)
        linarith
    have hc_eq : shift + t i • y = c := by
      simp [y, smul_smul, mul_inv_cancel₀ (htp i).ne']
    rw [← hc_eq]
    exact hbound (t i) (htm i) y hdist
  have hfirst (i : ℕ) :
      ENNReal.ofReal (K / (t i) ^ q) * blockLebesgue q (box i) ≤
        ∫⁻ c in box i, f c ∂blockLebesgue q := by
    rw [← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := blockLebesgue q) (hm i)] with c hc
    exact hpw i c hc
  have hmasses (i : ℕ) :
      ENNReal.ofReal (K * (2 * ε) ^ d) ≤ ∫⁻ c in box i, f c ∂blockLebesgue q := by
    apply le_trans _ (hfirst i)
    rw [hvol, ← ENNReal.ofReal_mul (by positivity : 0 ≤ K / t i ^ q)]
    apply ENNReal.ofReal_le_ofReal
    have hpow : (2 * ε * t i) ^ d = (2 * ε) ^ d * (t i) ^ d := mul_pow _ _ _
    rw [hpow, div_mul_eq_mul_div, ← mul_assoc, le_div_iff₀ (pow_pos (htp i) _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (htm i) hd)
      (show 0 ≤ K * (2 * ε) ^ d by positivity)
  apply top_unique
  calc
    ∞ = ∑' _ : ℕ, ENNReal.ofReal (K * (2 * ε) ^ d) :=
      (ENNReal.tsum_const_eq_top_of_ne_zero
        ((ENNReal.ofReal_pos.mpr (by positivity)).ne')).symm
    _ ≤ ∑' i, ∫⁻ c in box i, f c ∂blockLebesgue q := ENNReal.tsum_le_tsum hmasses
    _ = ∫⁻ c in ⋃ i, box i, f c ∂blockLebesgue q := (lintegral_iUnion hm hdis f).symm
    _ ≤ ∫⁻ c, f c ∂blockLebesgue q := lintegral_mono' Measure.restrict_le_self le_rfl

open Classical in
private lemma marginal_zero (n a : ℝ) (ha : 0 < a) (b : Fin 0 → ℝ) (W : Mat 0) :
    let f := fun c : Entries 0 =>
      if (scaleMatrix a b c).PosDef then ENNReal.ofReal (density n W (scaleMatrix a b c)) else 0
    (∫⁻ c, f c ∂blockLebesgue 0) = ENNReal.ofReal (density n W (scaleMatrix a b 0)) := by
  classical
  have : IsEmpty (BlockEntries 0) := ⟨fun k => Fin.elim0 k.val.1⟩
  have hV : scaleMatrix a b (0 : Entries 0) = a • (1 : Mat 0) := by
    ext (i | i) (j | j)
    · cases i
      cases j
      simp [scaleMatrix, fromBlocks_apply₁₁]
    all_goals exact Fin.elim0 (by assumption)
  have hpos : (scaleMatrix a b (0 : Entries 0)).PosDef :=
    hV.symm ▸ Matrix.PosDef.one.smul ha
  dsimp only
  rw [blockLebesgue, Measure.pi_of_empty _ (0 : Entries 0), lintegral_dirac, if_pos hpos]

end OMA.S_mo_398216

open OMA.S_mo_398216 in
theorem OMA.solution : type_of% @OMA.S_mo_398216.main := by
  classical
  intro q n a b W hn ha hW
  by_cases hq : q = 0
  · subst q
    rw [if_pos rfl]
    exact marginal_zero n a ha b W
  rw [if_neg hq]
  obtain ⟨ε, hε₀, hε, hb⟩ := neighborhood_bounds a b W
  let B := traceConstant a b W + (|traceTail a b W (identityEntries q)| + 1)
  let K := densityFactor n W * Real.exp (-B / 2) / (2 * a)
  have hK : 0 < K := by
    have hF := densityFactor_positive hn hW
    dsimp [K]
    positivity
  refine integral_of_boxes (Nat.pos_of_ne_zero hq) hε₀ hε hK (shiftEntries a b) _ ?_
  intro t ht y hy
  obtain ⟨hY, hd, htr⟩ := hb y hy
  obtain ⟨hV, hlow⟩ := density_lower_bound hn ha hW ht b hY hd htr
  rw [if_pos hV]
  exact ENNReal.ofReal_le_ofReal hlow
