import OMAStatements.S_mo_186203

open OMA.S_mo_186203

namespace FluctuationProof

private theorem exp_quadratic (u : ℝ) (hu : |u| ≤ 1) :
    Real.exp u - 1 ≤ u + u ^ 2 := by
  have h := (abs_le.mp (Real.exp_bound (n := 2) hu (by decide))).2
  norm_num [show 2 = 1 + 1 by decide, Finset.sum_range_succ, Nat.factorial, sq_abs] at h
  nlinarith only [h, sq_nonneg u]

theorem generator_certificate (N c x : ℝ) (hN : 1 ≤ N)
    (hc : (1 : ℝ) / 2 ≤ c) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    generator N c (lyapunov N c) x ≤
      (3 * c * exponentWeight c - exponentWeight c * N * x ^ 2) * lyapunov N c x := by
  let a := exponentWeight c
  let rUp := N * (c - x / 2)
  let rDown := N * (c + x / 2)
  let uUp := 2 * a * x + a / N
  let uDown := - (2 * a * x) + a / N
  let R := 8 * a ^ 2 * x ^ 2 + 2 * a ^ 2 / N
  let w := lyapunov N c x
  have hNp : 0 < N := by linarith
  have hc₀ : 0 ≤ c := by linarith
  have haDen : 0 < 32 * (c + 1) := by linarith
  have ha : 0 < a := one_div_pos.mpr haDen
  have haRel : 32 * (c + 1) * a = 1 := by
    change 32 * (c + 1) * (1 / (32 * (c + 1))) = 1
    field_simp [haDen.ne']
  have hcA : 0 ≤ c * a := mul_nonneg hc₀ ha.le
  have haBound : a ≤ 1 / 32 := by nlinarith only [haRel, hcA]
  have haSlope : 16 * c * a ≤ 1 := by nlinarith only [haRel, ha, hcA]
  have hRu : 0 ≤ rUp := mul_nonneg hNp.le (by linarith)
  have hRd : 0 ≤ rDown := mul_nonneg hNp.le (by linarith)
  have hsmall : 0 ≤ a / N := div_nonneg ha.le hNp.le
  have hsmall' : a / N ≤ a := div_le_self ha.le hN
  have hlarge : 0 ≤ 2 * a * x := by positivity
  have hlarge' : 2 * a * x ≤ 2 * a := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hx' (by positivity : 0 ≤ 2 * a)
  have huUp : |uUp| ≤ 1 := by
    dsimp only [uUp]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have huDown : |uDown| ≤ 1 := by
    dsimp only [uDown]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsquare : (a / N) ^ 2 ≤ a ^ 2 / N := by
    calc
      _ ≤ (a / N) * a := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left hsmall' hsmall
      _ = _ := by ring
  have hadd (p q : ℝ) : (p + q) ^ 2 ≤ 2 * p ^ 2 + 2 * q ^ 2 := by
    nlinarith only [sq_nonneg (p - q)]
  have hrem : 8 * a ^ 2 * x ^ 2 + 2 * (a / N) ^ 2 ≤ R := by
    dsimp only [R]
    rw [mul_div_assoc]
    linarith only [hsquare]
  have hsUp : uUp ^ 2 ≤ R := by
    calc
      _ ≤ 2 * (2 * a * x) ^ 2 + 2 * (a / N) ^ 2 := hadd _ _
      _ = 8 * a ^ 2 * x ^ 2 + 2 * (a / N) ^ 2 := by ring
      _ ≤ _ := hrem
  have hsDown : uDown ^ 2 ≤ R := by
    calc
      _ ≤ 2 * (-(2 * a * x)) ^ 2 + 2 * (a / N) ^ 2 := hadd _ _
      _ = 8 * a ^ 2 * x ^ 2 + 2 * (a / N) ^ 2 := by ring
      _ ≤ _ := hrem
  have hbUp : Real.exp uUp - 1 ≤ uUp + R := by linarith only [exp_quadratic uUp huUp, hsUp]
  have hbDown : Real.exp uDown - 1 ≤ uDown + R := by linarith only [exp_quadratic uDown huDown, hsDown]
  have hUpValue : lyapunov N c (x + 1 / N) = w * Real.exp uUp := by
    unfold lyapunov
    rw [show w = Real.exp (a * N * x ^ 2) from rfl, ← Real.exp_add]
    congr 1
    dsimp only [uUp]
    field_simp [hNp.ne']
    ring
  have hDownValue : lyapunov N c (x - 1 / N) = w * Real.exp uDown := by
    unfold lyapunov
    rw [show w = Real.exp (a * N * x ^ 2) from rfl, ← Real.exp_add]
    congr 1
    dsimp only [uDown]
    field_simp [hNp.ne']
    ring
  have hw : 0 ≤ w := (Real.exp_pos _).le
  have hUpTerm : (if x < 1 then rUp * (Real.exp uUp - 1) else 0) ≤ rUp * (Real.exp uUp - 1) := by
    split_ifs
    · rfl
    · exact mul_nonneg hRu (sub_nonneg.mpr (Real.one_le_exp (add_nonneg hlarge hsmall)))
  have hDownTerm :
      (if 0 < x then rDown * (Real.exp uDown - 1) else 0) ≤ rDown * (Real.exp uDown - 1) := by
    split_ifs with h
    · rfl
    · have hzero : x = 0 := le_antisymm (le_of_not_gt h) hx
      have hu₀ : 0 ≤ uDown := by
        dsimp only [uDown]
        rw [hzero, mul_zero, neg_zero, zero_add]
        exact hsmall
      exact mul_nonneg hRd (sub_nonneg.mpr (Real.one_le_exp hu₀))
  have hgen : generator N c (lyapunov N c) x =
      ((if x < 1 then rUp * (Real.exp uUp - 1) else 0) +
        (if 0 < x then rDown * (Real.exp uDown - 1) else 0)) * w := by
    unfold generator
    rw [hUpValue, hDownValue]
    change (if x < 1 then rUp * (w * Real.exp uUp - w) else 0) +
      (if 0 < x then rDown * (w * Real.exp uDown - w) else 0) = _
    by_cases hu : x < 1 <;> by_cases hd : 0 < x <;> simp only [hu, hd, if_true, if_false] <;> ring
  have hfull := add_le_add (mul_le_mul_of_nonneg_left hbUp hRu) (mul_le_mul_of_nonneg_left hbDown hRd)
  have hsum :
      rUp * (uUp + R) + rDown * (uDown + R) =
        -2 * a * N * x ^ 2 + 2 * c * a + 16 * c * a ^ 2 * N * x ^ 2 + 4 * c * a ^ 2 := by
    dsimp only [rUp, rDown, uUp, uDown, R]
    field_simp [hNp.ne']
    ring
  have hSlope : 16 * c * a ^ 2 * N * x ^ 2 ≤ a * N * x ^ 2 := by
    have h := mul_le_mul_of_nonneg_right haSlope
      (show 0 ≤ a * N * x ^ 2 by positivity)
    nlinarith only [h]
  have hConst : 4 * c * a ^ 2 ≤ c * a := by
    have h := mul_le_mul_of_nonneg_right (show 4 * a ≤ 1 by linarith only [haBound]) hcA
    nlinarith only [h]
  rw [hgen]
  apply mul_le_mul_of_nonneg_right _ hw
  refine (add_le_add hUpTerm hDownTerm).trans (hfull.trans ?_)
  rw [hsum]
  linarith only [hSlope, hConst]

end FluctuationProof

open Matrix

namespace FluctuationGrid

theorem grid_nonneg {N : ℕ} (i : Fin (N + 1)) : 0 ≤ grid i := by unfold grid; positivity

theorem grid_le_one {N : ℕ} (hN : 0 < N) (i : Fin (N + 1)) : grid i ≤ 1 := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  apply (div_le_one hNr).mpr
  exact_mod_cast (Nat.le_of_lt_succ i.isLt)

theorem jump_offdiag {N : ℕ} (hN : 0 < N) (c : ℝ) (hc : (1 : ℝ) / 2 ≤ c)
    (i j : Fin (N + 1)) (hij : i ≠ j) : 0 ≤ jumpMatrix N c i j := by
  have hu : 0 ≤ (N : ℝ) * (c - grid i / 2) := by
    exact mul_nonneg (by positivity) (by linarith [grid_le_one hN i])
  have hd : 0 ≤ (N : ℝ) * (c + grid i / 2) := by
    exact mul_nonneg (by positivity) (by linarith [grid_nonneg i])
  have hb (k : Fin (N + 1)) : 0 ≤ basisEntry k j := by unfold basisEntry; split <;> norm_num
  have he : basisEntry i j = 0 := by simp [basisEntry, Ne.symm hij]
  unfold jumpMatrix
  simp only [he, sub_zero]
  apply add_nonneg
  · split
    · apply mul_nonneg hu (hb _)
    · exact le_rfl
  · split
    · exact mul_nonneg hd (hb _)
    · exact le_rfl

private theorem sum_basis {N : ℕ} (f : Fin (N + 1) → ℝ) (i j : Fin (N + 1)) (rate : ℝ) :
    ∑ k, (rate * (basisEntry j k - basisEntry i k)) * f k = rate * (f j - f i) := by
  have eval (k : Fin (N + 1)) : (∑ l, basisEntry k l * f l) = f k := by
    simp only [basisEntry, ite_mul, one_mul, zero_mul]
    simp [Finset.sum_ite_eq']
  calc
    _ = rate * ((∑ k, basisEntry j k * f k) - ∑ k, basisEntry i k * f k) := by
      simp only [mul_assoc, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by rw [eval, eval]

theorem grid_generator {N : ℕ} (hN : 0 < N) (c : ℝ)
    (f : ℝ → ℝ) (i : Fin (N + 1)) :
    (jumpMatrix N c *ᵥ (fun j => f (grid j))) i = generator (N : ℝ) c f (grid i) := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hUp : grid i < 1 ↔ i.val < N := by
    rw [grid, div_lt_one hNr]
    exact_mod_cast (show (i.val : ℝ) < (N : ℝ) ↔ i.val < N by exact_mod_cast Iff.rfl)
  have hDown : 0 < grid i ↔ 0 < i.val := by
    rw [grid, lt_div_iff₀ hNr, zero_mul]
    exact_mod_cast (show (0 : ℝ) < (i.val : ℝ) ↔ 0 < i.val by exact_mod_cast Iff.rfl)
  have hUpValue (h : i.val < N) : grid (stepUp i h) = grid i + 1 / (N : ℝ) := by
    simp [grid, stepUp, Nat.cast_add, add_div]
  have hDownValue (h : 0 < i.val) : grid (stepDown i) = grid i - 1 / (N : ℝ) := by
    simp [grid, stepDown, Nat.cast_sub (Nat.succ_le_of_lt h), sub_div]
  rw [Matrix.mulVec_apply_eq_sum]
  unfold jumpMatrix generator
  simp only [add_mul, Finset.sum_add_distrib, hUp, hDown]
  have hU :
      (∑ j, (if h : i.val < N then
        (N : ℝ) * (c - grid i / 2) * (basisEntry (stepUp i h) j - basisEntry i j)
      else 0) * f (grid j)) =
      if i.val < N then (N : ℝ) * (c - grid i / 2) * (f (grid i + 1 / (N : ℝ)) - f (grid i))
      else 0 := by
    by_cases h : i.val < N
    · simp only [dif_pos h, if_pos h]
      rw [sum_basis (fun j => f (grid j)), hUpValue h]
    · simp [h]
  have hD :
      (∑ j, (if 0 < i.val then
        (N : ℝ) * (c + grid i / 2) * (basisEntry (stepDown i) j - basisEntry i j)
      else 0) * f (grid j)) =
      if 0 < i.val then (N : ℝ) * (c + grid i / 2) * (f (grid i - 1 / (N : ℝ)) - f (grid i))
      else 0 := by
    by_cases h : 0 < i.val
    · simp only [if_pos h]
      rw [sum_basis (fun j => f (grid j)), hDownValue h]
    · simp [h]
  rw [hU, hD]

theorem grid_certificate {N : ℕ} (hN : 0 < N) (c : ℝ) (hc : (1 : ℝ) / 2 ≤ c)
    (i : Fin (N + 1)) :
    (jumpMatrix N c *ᵥ (fun j => lyapunov (N : ℝ) c (grid j))) i +
        (exponentWeight c * (N : ℝ) * (grid i) ^ 2) * lyapunov (N : ℝ) c (grid i) ≤
      (3 * c * exponentWeight c) * lyapunov (N : ℝ) c (grid i) := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hN
  have h := FluctuationProof.generator_certificate (N : ℝ) c (grid i) hn hc
    (grid_nonneg i) (grid_le_one hN i)
  rw [grid_generator hN c (lyapunov (N : ℝ) c)]
  linarith [h]

theorem test_ge_one {N : ℕ} (c : ℝ) (hc : (1 : ℝ) / 2 ≤ c)
    (i : Fin (N + 1)) : 1 ≤ lyapunov (N : ℝ) c (grid i) := by
  unfold lyapunov exponentWeight
  apply Real.one_le_exp
  have hc₁ : 0 ≤ c + 1 := by linarith
  positivity

end FluctuationGrid

/-!
# Domination of finite Feynman–Kac matrix semigroups

An entrywise positive supersolution for a matrix with nonnegative off-diagonal
entries bounds the associated exponential semigroup. Adding a scalar identity
makes every entry nonnegative, so the bound follows by comparing all powers and
summing the exponential series.
-/

open scoped Matrix Matrix.Norms.Operator BigOperators

namespace FeynmanKacDominance

open NormedSpace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Mat (ι : Type*) := Matrix ι ι ℝ

omit [DecidableEq ι] in
private lemma mulVec_mono {A : Mat ι} (hA : ∀ i j, 0 ≤ A i j) {u v : ι → ℝ}
    (h : ∀ i, u i ≤ v i) (i : ι) : (A *ᵥ u) i ≤ (A *ᵥ v) i := by
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (h j) (hA i j)

private lemma mulVec_pow_bound {A : Mat ι} (hA : ∀ i j, 0 ≤ A i j) {u v : ι → ℝ}
    (hu : ∀ i, u i ≤ v i) {c : ℝ} (hc : 0 ≤ c) (hv : ∀ i, (A *ᵥ v) i ≤ c * v i)
    (n : ℕ) (i : ι) : (A ^ n *ᵥ u) i ≤ c ^ n * v i := by
  induction n generalizing i with
  | zero => simpa only [pow_zero, one_mulVec, one_mul] using hu i
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec]
    calc
      _ ≤ (A *ᵥ (c ^ n • v)) i := mulVec_mono hA ih i
      _ = c ^ n * (A *ᵥ v) i := by rw [mulVec_smul]; rfl
      _ ≤ c ^ n * (c * v i) := mul_le_mul_of_nonneg_left (hv i) (pow_nonneg hc n)
      _ = c ^ (n + 1) * v i := by rw [pow_succ, mul_assoc]

private def rowEval (u : ι → ℝ) (i : ι) : Mat ι →ₗ[ℝ] ℝ where
  toFun A := (A *ᵥ u) i
  map_add' A B := by rw [add_mulVec]; rfl
  map_smul' c A := by rw [smul_mulVec]; rfl

omit [DecidableEq ι] in
private lemma rowEval_continuous (u : ι → ℝ) (i : ι) : Continuous (rowEval u i) := by
  change Continuous (fun A : Mat ι ↦ ∑ j, A i j * u j)
  exact continuous_finsetSum _ fun j _ ↦ ((continuous_apply j).comp (continuous_apply i)).mul_const _

private lemma nonneg_semigroup_bound {A : Mat ι} (hA : ∀ i j, 0 ≤ A i j) {u v : ι → ℝ}
    (hu : ∀ i, u i ≤ v i) {c : ℝ} (hc : 0 ≤ c) (hv : ∀ i, (A *ᵥ v) i ≤ c * v i)
    (i : ι) : (exp A *ᵥ u) i ≤ Real.exp c * v i := by
  have lhs : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹) * (A ^ n *ᵥ u) i)
      ((exp A *ᵥ u) i) := by
    have hseries : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹) • A ^ n) (exp A) := by
      rw [exp_eq_tsum ℝ]
      exact (expSeries_summable' (𝕂 := ℝ) A).hasSum
    have h := hseries.map (rowEval u i) (rowEval_continuous u i)
    simpa only [Function.comp_def, rowEval, LinearMap.coe_mk, AddHom.coe_mk, smul_mulVec,
      Pi.smul_apply, smul_eq_mul] using h
  have rhs : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹) * c ^ n * v i)
      (Real.exp c * v i) := by
    have h := (expSeries_summable' (𝕂 := ℝ) c).hasSum.mul_right (v i)
    rw [← congrFun (exp_eq_tsum ℝ) c, ← Real.exp_eq_exp_ℝ] at h
    exact h
  rw [← lhs.tsum_eq, ← rhs.tsum_eq]
  refine lhs.summable.tsum_le_tsum (fun n ↦ ?_) rhs.summable
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mulVec_pow_bound hA hu hc hv n i) (by positivity)

private lemma exp_smul_one (s : ℝ) : exp (s • (1 : Mat ι)) = Real.exp s • (1 : Mat ι) := by
  have h := map_exp (algebraMap ℝ (Mat ι)) (continuous_algebraMap ℝ (Mat ι)) s
  rw [← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one] at h
  exact h.symm

/-- A supersolution bounds the finite matrix exponential on every dominated input. -/
theorem semigroup_bound (A : Mat ι) (hA : ∀ i j, i ≠ j → 0 ≤ A i j)
    (u v : ι → ℝ) (hu : ∀ i, u i ≤ v i) (K t : ℝ) (ht : 0 ≤ t)
    (hv : ∀ i, (A *ᵥ v) i ≤ K * v i) (i : ι) :
    (exp (t • A) *ᵥ u) i ≤ Real.exp (K * t) * v i := by
  let shift := |K| + ∑ j : ι, |A j j|
  have hK : 0 ≤ K + shift := by
    unfold shift
    have hsum : 0 ≤ ∑ j : ι, |A j j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    linarith [neg_abs_le K]
  let B := A + shift • (1 : Mat ι)
  have hB : ∀ j k, 0 ≤ (t • B) j k := by
    intro j k
    apply mul_nonneg ht
    by_cases heq : j = k
    · subst k
      have hd : |A j j| ≤ ∑ k : ι, |A k k| :=
        Finset.single_le_sum (f := fun k ↦ |A k k|) (fun k _ ↦ abs_nonneg _) (Finset.mem_univ j)
      simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      dsimp [shift]
      linarith [neg_abs_le (A j j), abs_nonneg K]
    · simp [B, Matrix.one_apply_ne heq, hA j k heq]
  have hvB (j : ι) : ((t • B) *ᵥ v) j ≤ (t * (K + shift)) * v j := by
    rw [smul_mulVec]
    change t * (B *ᵥ v) j ≤ _
    rw [show B = A + shift • (1 : Mat ι) from rfl, add_mulVec, smul_mulVec, one_mulVec]
    change t * ((A *ᵥ v) j + shift * v j) ≤ _
    calc
      _ ≤ t * (K * v j + shift * v j) := mul_le_mul_of_nonneg_left (add_le_add (hv j) le_rfl) ht
      _ = _ := by ring
  have h := nonneg_semigroup_bound hB hu (mul_nonneg ht hK) hvB i
  have hcomm : Commute (t • A) ((t * shift) • (1 : Mat ι)) :=
    (Commute.one_right (t • A)).smul_right (t * shift)
  have hexp : exp (t • B) = Real.exp (t * shift) • exp (t • A) := by
    dsimp only [B]
    rw [smul_add, smul_smul, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one,
      Matrix.mul_smul, mul_one]
  rw [hexp, smul_mulVec] at h
  change Real.exp (t * shift) * (exp (t • A) *ᵥ u) i ≤ _ at h
  have hrhs : Real.exp (t * (K + shift)) = Real.exp (t * shift) * Real.exp (K * t) := by
    rw [show t * (K + shift) = t * shift + K * t by ring, Real.exp_add]
  rw [hrhs, mul_assoc] at h
  exact le_of_mul_le_mul_left h (Real.exp_pos _)

/-- Pointwise bound for the Feynman–Kac semigroup of a finite tilted generator. -/
theorem tilted_bound (Q : Mat ι) (V f : ι → ℝ) (K t : ℝ) (ht : 0 ≤ t)
    (hQ : ∀ i j, i ≠ j → 0 ≤ Q i j) (hf : ∀ i, 1 ≤ f i)
    (hcert : ∀ i, (Q *ᵥ f) i + V i * f i ≤ K * f i) (i : ι) :
    (exp (t • (Q + diagonal V)) *ᵥ (fun _ ↦ 1)) i ≤ Real.exp (K * t) * f i := by
  apply semigroup_bound _ _ _ _ hf K t ht _ i
  · intro j k hjk
    simpa [Matrix.diagonal_apply_ne _ hjk] using hQ j k hjk
  · intro j
    rw [add_mulVec, Pi.add_apply, mulVec_diagonal]
    exact hcert j

end FeynmanKacDominance



/-!
# From a tilted-generator certificate to a finite-time occupation tail

The path-space Feynman–Kac identity is an explicit hypothesis. The matrix
semigroup domination and the subsequent exponential Markov bound are proved
here, with the squared-energy comparison given separately as a real inequality.
-/

open scoped Matrix BigOperators ENNReal

namespace FeynmanKacTail

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

theorem exponential_tail (μ : Measure Ω) (energy : Ω → ℝ) (hmeas : Measurable energy)
    (a logBound threshold : ℝ) (ha : 0 < a)
    (hm : ∫⁻ ω, ENNReal.ofReal (Real.exp (a * energy ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp logBound)) :
    μ {ω | threshold ≤ energy ω} ≤ ENNReal.ofReal (Real.exp (logBound - a * threshold)) := by
  let exponent (ω : Ω) := ENNReal.ofReal (Real.exp (a * energy ω))
  let epsilon := ENNReal.ofReal (Real.exp (a * threshold))
  have hmeas' : Measurable exponent :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul hmeas)).ennreal_ofReal
  have hpos : 0 < Real.exp (a * threshold) := Real.exp_pos _
  have heps : epsilon ≠ 0 := by simp [epsilon, hpos]
  have hfin : epsilon ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    _ ≤ μ {ω | epsilon ≤ exponent ω} := by
      apply measure_mono
      intro ω hω
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ha.le))
    _ ≤ (∫⁻ ω, exponent ω ∂μ) / epsilon := meas_ge_le_lintegral_div hmeas'.aemeasurable heps hfin
    _ ≤ ENNReal.ofReal (Real.exp logBound) / epsilon := by gcongr
    _ = _ := by
      unfold epsilon
      rw [← ENNReal.ofReal_div_of_pos hpos, ← Real.exp_sub]

theorem time_average_tail (μ : Measure Ω) (average energy : Ω → ℝ)
    (hmeas : Measurable energy) (a logBound n t C : ℝ)
    (ha : 0 < a) (hn : 0 < n) (ht : 0 < t) (hC : 0 ≤ C)
    (hcs : ∀ ω, t * n * (average ω) ^ 2 ≤ energy ω)
    (hm : ∫⁻ ω, ENNReal.ofReal (Real.exp (a * energy ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp logBound)) :
    μ {ω | C / Real.sqrt n < average ω} ≤ ENNReal.ofReal (Real.exp (logBound - a * (C ^ 2 * t))) := by
  refine (measure_mono ?_).trans (exponential_tail μ energy hmeas a logBound (C ^ 2 * t) ha hm)
  intro ω hω
  change C / Real.sqrt n < average ω at hω
  have hscaled := (div_lt_iff₀ (Real.sqrt_pos.mpr hn)).mp hω
  have hsq : C ^ 2 ≤ (average ω * Real.sqrt n) ^ 2 := by
    exact pow_le_pow_left₀ hC hscaled.le 2
  calc
    C ^ 2 * t ≤ (average ω * Real.sqrt n) ^ 2 * t := mul_le_mul_of_nonneg_right hsq ht.le
    _ = t * n * (average ω) ^ 2 := by rw [mul_pow, Real.sq_sqrt hn.le]; ring
    _ ≤ energy ω := hcs ω

open NormedSpace Matrix in
/-- The finite matrix certificate controls the occupation tail once the path and matrix moments agree. -/
theorem time_average_tail_of_tilted_generator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) (average energy : Ω → ℝ) (hmeas : Measurable energy)
    (Q : Matrix ι ι ℝ) (V w : ι → ℝ) (a K x₀ n t C : ℝ) (i₀ : ι)
    (ha : 0 < a) (hn : 0 < n) (ht : 0 < t) (hC : 0 ≤ C)
    (hQ : ∀ i j, i ≠ j → 0 ≤ Q i j) (hw : ∀ i, 1 ≤ w i)
    (hcert : ∀ i, (Q *ᵥ w) i + V i * w i ≤ K * w i)
    (hinitial : w i₀ = Real.exp x₀)
    (hcs : ∀ ω, t * n * (average ω) ^ 2 ≤ energy ω)
    (hfk : ∫⁻ ω, ENNReal.ofReal (Real.exp (a * energy ω)) ∂μ =
      ENNReal.ofReal ((exp (t • (Q + diagonal V)) *ᵥ (fun _ ↦ 1)) i₀)) :
    μ {ω | C / Real.sqrt n < average ω} ≤
      ENNReal.ofReal (Real.exp (K * t + x₀ - a * (C ^ 2 * t))) := by
  apply time_average_tail μ average energy hmeas a (K * t + x₀) n t C ha hn ht hC hcs
  rw [hfk, Real.exp_add, ← hinitial]
  exact ENNReal.ofReal_le_ofReal (FeynmanKacDominance.tilted_bound Q V w K t ht.le hQ hw hcert i₀)

end FeynmanKacTail


namespace FluctuationGrid

theorem stationary_test_bound {N : ℕ} (hN : 0 < N) (c : ℝ) (hc : (1 : ℝ) / 2 ≤ c)
    (pi : Fin (N + 1) → ℝ) (hpi : ∀ i, 0 ≤ pi i) (hmass : (∑ i, pi i) = 1)
    (hstation : (∑ i, pi i * (jumpMatrix N c *ᵥ (fun j => lyapunov (N : ℝ) c (grid j))) i) = 0) :
    (∑ i, pi i * lyapunov (N : ℝ) c (grid i)) ≤ 2 * Real.exp (6 * c * exponentWeight c) := by
  let a := exponentWeight c
  let Y (i : Fin (N + 1)) := (N : ℝ) * (grid i) ^ 2
  let F (i : Fin (N + 1)) := lyapunov (N : ℝ) c (grid i)
  let QF (i : Fin (N + 1)) := (jumpMatrix N c *ᵥ F) i
  let M := Real.exp (6 * c * a)
  have ha : 0 < a := by
    change 0 < 1 / (32 * (c + 1))
    exact one_div_pos.mpr (by linarith)
  have hc₀ : 0 < c := by linarith
  have hM : 0 ≤ M := (Real.exp_pos _).le
  have hF (i : Fin (N + 1)) : 0 ≤ F i := (Real.exp_pos _).le
  have hY (i : Fin (N + 1)) : 0 ≤ Y i := by unfold Y; positivity
  have hgenerator (i : Fin (N + 1)) : QF i + (a * (Y i - 3 * c)) * F i ≤ 0 := by
    have h := grid_certificate hN c hc i
    change QF i + (a * (N : ℝ) * (grid i) ^ 2) * F i ≤ (3 * c * a) * F i at h
    dsimp only [Y]
    linarith only [h]
  have hsum := Finset.sum_nonpos (s := Finset.univ) (fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (hpi i) (hgenerator i))
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  change (∑ i, pi i * QF i) = 0 at hstation
  rw [hstation, zero_add] at hsum
  have hscaled : (∑ i, pi i * ((a * (Y i - 3 * c)) * F i)) =
      a * (∑ i, pi i * ((Y i - 3 * c) * F i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hscaled] at hsum
  have hdrift : (∑ i, pi i * ((Y i - 3 * c) * F i)) ≤ 0 := by
    apply (mul_le_mul_iff_of_pos_left ha).mp
    simpa only [mul_zero] using hsum
  have hpt (i : Fin (N + 1)) : (3 * c) * F i ≤ (Y i - 3 * c) * F i + 6 * c * M := by
    by_cases hi : 6 * c ≤ Y i
    · have h := mul_le_mul_of_nonneg_right (show 3 * c ≤ Y i - 3 * c by linarith) (hF i)
      linarith only [h, mul_nonneg (show 0 ≤ 6 * c by linarith) hM]
    · have hFM : F i ≤ M := by
        apply Real.exp_le_exp.mpr
        change a * (N : ℝ) * (grid i) ^ 2 ≤ 6 * c * a
        have h := mul_le_mul_of_nonneg_left (le_of_not_ge hi) ha.le
        dsimp only [Y] at h
        linarith only [h]
      have h₁ := mul_le_mul_of_nonneg_left hFM (show 0 ≤ 6 * c by linarith)
      have h₂ := mul_nonneg (hY i) (hF i)
      linarith only [h₁, h₂]
  have hfinal := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hpt i) (hpi i))
  have hleft : (∑ i, pi i * ((3 * c) * F i)) = (3 * c) * ∑ i, pi i * F i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hright : (∑ i, pi i * (6 * c * M)) = (6 * c * M) * ∑ i, pi i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [mul_add, Finset.sum_add_distrib, hleft, hright, hmass, mul_one] at hfinal
  change (∑ i, pi i * F i) ≤ 2 * M
  apply (mul_le_mul_iff_of_pos_left (show 0 < 3 * c by linarith)).mp
  linarith only [hfinal, hdrift]

end FluctuationGrid

theorem OMA.solution : type_of% @OMA.S_mo_186203.main := by
  refine ⟨FluctuationProof.generator_certificate, ?_, ?_, ?_⟩
  · intro N c t hN hc ht i
    exact FeynmanKacDominance.tilted_bound (FluctuationGrid.jumpMatrix N c)
      (fun j => exponentWeight c * (N : ℝ) * (FluctuationGrid.grid j) ^ 2)
      (fun j => lyapunov (N : ℝ) c (FluctuationGrid.grid j))
      (3 * c * exponentWeight c) t ht
      (FluctuationGrid.jump_offdiag hN c hc)
      (FluctuationGrid.test_ge_one c hc) (FluctuationGrid.grid_certificate hN c hc) i
  · intro Ω _ μ average energy hmeas N c t C hN hc ht hC i hcs hfk
    have ha : 0 < exponentWeight c := by
      unfold exponentWeight
      apply one_div_pos.mpr
      linarith
    have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
    exact FeynmanKacTail.time_average_tail_of_tilted_generator μ average energy hmeas
      (FluctuationGrid.jumpMatrix N c)
      (fun j => exponentWeight c * (N : ℝ) * (FluctuationGrid.grid j) ^ 2)
      (fun j => lyapunov (N : ℝ) c (FluctuationGrid.grid j))
      (exponentWeight c) (3 * c * exponentWeight c)
      (exponentWeight c * (N : ℝ) * (FluctuationGrid.grid i) ^ 2) (N : ℝ) t C i ha hNr ht hC
      (FluctuationGrid.jump_offdiag hN c hc)
      (FluctuationGrid.test_ge_one c hc) (FluctuationGrid.grid_certificate hN c hc) rfl hcs hfk

  · intro N c hN hc pi hpi hmass hstation
    exact FluctuationGrid.stationary_test_bound hN c hc pi hpi hmass hstation

