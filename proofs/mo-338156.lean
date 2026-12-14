import OMAStatements.S_mo_338156
import Mathlib

-- Problem: Random matrices from QR
-- Statement: statements/mo-338156.lean (declaration OMA.S_mo_338156.main)
-- Credit: @mjkang-estrella

/-!
Proof of the Bartlett decomposition for the QR factor of a square Gaussian matrix.

Plan: process the columns `x 0, x 1, ...` one at a time (Gram-Schmidt, `cols`/`fam`). For a fixed
orthonormal family `u 0, ..., u (p-1)`, the coordinates of a fresh Gaussian column in an orthonormal
basis extending that family are i.i.d. Gaussian (`gam_eq_onb`), so the new column of `R` has the law
`colLaw p` whatever the earlier columns were (`out_law`); Fubini (`map_prod_of_ae`) then gives
independence of the columns (`cols_law`). Positivity of the diagonal holds a.s. (no atom of the chi law
at `0`), the columns of `Q` are the Gram-Schmidt vectors (`QR_of_pos`), and any other positive-diagonal
QR factor equals this one (`qr_unique`), so its law is the same.
-/

open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set Matrix

namespace QRP





lemma diag_mul_upper {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : ∀ i j, j < i → X i j = 0)
    (hY : ∀ i j, j < i → Y i j = 0) (i : Fin n) : (X * Y) i i = X i i * Y i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with h | h
    · rw [hX i k h, zero_mul]
    · rw [hY k i h, mul_zero]
  · simp

lemma upper_mul {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : ∀ i j, j < i → X i j = 0)
    (hY : ∀ i j, j < i → Y i j = 0) : ∀ i j, j < i → (X * Y) i j = 0 := by
  intro i j hji
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k < i
  · rw [hX i k hk, zero_mul]
  · rw [hY k j (lt_of_lt_of_le hji (not_lt.1 hk)), mul_zero]

lemma orth_upper_pos_eq_one {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    (hup : ∀ i j, j < i → U i j = 0) (hpos : ∀ i, 0 < U i i) : U = 1 := by
  have hinv : U⁻¹ = Uᵀ := Matrix.inv_eq_left_inv hU
  have hbt : U.BlockTriangular id := fun i j h => hup i j h
  letI : Invertible U := invertibleOfLeftInverse _ _ hU
  have hbt' : (U⁻¹).BlockTriangular id := blockTriangular_inv_of_blockTriangular hbt
  rw [hinv] at hbt'
  have hlow : ∀ i j, i < j → U i j = 0 := fun i j h => by
    have := hbt' (i := j) (j := i) h
    simpa [Matrix.transpose_apply] using this
  have hdiag : ∀ i j, i ≠ j → U i j = 0 := fun i j h => by
    rcases lt_or_gt_of_ne h with h | h
    · exact hlow i j h
    · exact hup i j h
  have hsq : ∀ i, U i i * U i i = 1 := by
    intro i
    have := congrFun (congrFun hU i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at this
    · simpa using this
    · intro k _ hk; rw [Matrix.transpose_apply, hdiag k i hk, zero_mul]
    · simp
  ext i j
  by_cases h : i = j
  · subst h
    have h1 := hsq i
    have h2 := hpos i
    have h3 : (U i i - 1) * (U i i + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · simp only [Matrix.one_apply_eq]; linarith
    · linarith
  · rw [hdiag i j h, Matrix.one_apply_ne h]

lemma orth_transpose {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Qᵀ * Q = 1 := by
  have := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hQ
  simpa [Matrix.star_eq_conjTranspose] using this

lemma qr_unique {A Q Q' R R' : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hQ' : Q' ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hR : ∀ i j, j < i → R i j = 0) (hR' : ∀ i j, j < i → R' i j = 0)
    (hRp : ∀ i, 0 < R i i) (hRp' : ∀ i, 0 < R' i i) (h : A = Q * R) (h' : A = Q' * R') :
    R = R' := by
  have hQ1 := orth_transpose hQ
  have hQ1' := orth_transpose hQ'
  have hgram : Rᵀ * R = R'ᵀ * R' := by
    have e1 : Aᵀ * A = Rᵀ * R := by
      rw [h, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ1, Matrix.one_mul]
    have e2 : Aᵀ * A = R'ᵀ * R' := by
      rw [h', Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q'ᵀ, hQ1',
        Matrix.one_mul]
    rw [← e1, e2]
  have hbt : R.BlockTriangular id := fun i j h => hR i j h
  have hdet : R.det = ∏ i, R i i := Matrix.det_of_isUpperTriangular hbt
  have hdet0 : IsUnit R.det := by
    rw [hdet]
    exact (Finset.prod_ne_zero_iff.2 fun i _ => (hRp i).ne').isUnit
  letI : Invertible R := Matrix.invertibleOfIsUnitDet R hdet0
  have hRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hdet0
  have hRinv' : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hdet0
  have hbti : (R⁻¹).BlockTriangular id := blockTriangular_inv_of_blockTriangular hbt
  have hRi : ∀ i j, j < i → R⁻¹ i j = 0 := fun i j h => hbti h
  set U := R' * R⁻¹ with hUdef
  have hUt : Uᵀ * U = 1 := by
    rw [hUdef, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R'ᵀ, ← hgram,
      Matrix.mul_assoc, hRinv, Matrix.mul_one, ← Matrix.transpose_mul, hRinv,
      Matrix.transpose_one]
  have hUu : ∀ i j, j < i → U i j = 0 := upper_mul hR' hRi
  have hUp : ∀ i, 0 < U i i := by
    intro i
    have h1 : R i i * R⁻¹ i i = 1 := by
      rw [← diag_mul_upper hR hRi i, hRinv, Matrix.one_apply_eq]
    have h2 : 0 < R⁻¹ i i := by
      have := hRp i
      by_contra hc
      push Not at hc
      nlinarith
    rw [hUdef, diag_mul_upper hR' hRi i]
    exact mul_pos (hRp' i) h2
  have hU1 : U = 1 := orth_upper_pos_eq_one hUt hUu hUp
  calc R = 1 * R := (Matrix.one_mul R).symm
    _ = U * R := by rw [hU1]
    _ = R' := by rw [hUdef, Matrix.mul_assoc, hRinv', Matrix.mul_one]






noncomputable def res (u : Fin n → EuclideanSpace ℝ (Fin n)) (p : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < p), ⟪u i, x⟫ • u i

noncomputable def out (u : Fin n → EuclideanSpace ℝ (Fin n)) (p : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ := fun i =>
  if (i : ℕ) < p then ⟪u i, x⟫ else if (i : ℕ) = p then ‖res u p x‖ else 0

noncomputable def aug (u : Fin n → EuclideanSpace ℝ (Fin n)) (p : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin n → EuclideanSpace ℝ (Fin n) := fun i =>
  if (i : ℕ) = p then ‖res u p x‖⁻¹ • res u p x else u i

noncomputable def cols : (m : ℕ) → (Fin n → EuclideanSpace ℝ (Fin n)) → ℕ →
    (Fin m → EuclideanSpace ℝ (Fin n)) → (Fin m → Fin n → ℝ)
  | 0, _, _, _ => fun j => Fin.elim0 j
  | m + 1, u, p, x => Fin.cons (out u p (x 0)) (cols m (aug u p (x 0)) (p + 1) (Fin.tail x))

noncomputable def fam : (m : ℕ) → (Fin n → EuclideanSpace ℝ (Fin n)) → ℕ →
    (Fin m → EuclideanSpace ℝ (Fin n)) → (Fin n → EuclideanSpace ℝ (Fin n))
  | 0, u, _, _ => u
  | m + 1, u, p, x => fam m (aug u p (x 0)) (p + 1) (Fin.tail x)

def ON (p : ℕ) (u : Fin n → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i k : Fin n, (i : ℕ) < p → (k : ℕ) < p → ⟪u i, u k⟫ = if i = k then 1 else 0

lemma cols_zero' (m : ℕ) (u : Fin n → EuclideanSpace ℝ (Fin n)) (p : ℕ)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) : cols (m + 1) u p x 0 = out u p (x 0) := by
  simp [cols]

lemma cols_succ' (m : ℕ) (u : Fin n → EuclideanSpace ℝ (Fin n)) (p : ℕ)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    cols (m + 1) u p x j.succ = cols m (aug u p (x 0)) (p + 1) (Fin.tail x) j := by
  simp [cols]

lemma fam_lt : ∀ (m : ℕ) (u : Fin n → EuclideanSpace ℝ (Fin n)) (p : ℕ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin n), (i : ℕ) < p → fam m u p x i = u i
  | 0, _, _, _, _, _ => rfl
  | m + 1, u, p, x, i, h => by
    rw [fam, fam_lt m _ (p + 1) _ i (by omega)]
    simp [aug, show (i : ℕ) ≠ p by omega]

lemma fam_p (m : ℕ) (u : Fin n → EuclideanSpace ℝ (Fin n)) (p : ℕ)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) (i : Fin n) (h : (i : ℕ) = p) :
    fam (m + 1) u p x i = ‖res u p (x 0)‖⁻¹ • res u p (x 0) := by
  rw [fam, fam_lt m _ (p + 1) _ i (by omega)]
  simp [aug, h]

lemma res_eq_smul (u : Fin n → EuclideanSpace ℝ (Fin n)) (p : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖res u p x‖ • (‖res u p x‖⁻¹ • res u p x) = res u p x := by
  by_cases h : res u p x = 0
  · simp [h]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

lemma out_p (u : Fin n → EuclideanSpace ℝ (Fin n)) (p : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (h : (i : ℕ) = p) : out u p x i = ‖res u p x‖ := by
  simp [out, h]

lemma expand : ∀ (m : ℕ) (u : Fin n → EuclideanSpace ℝ (Fin n)) (p : ℕ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)), p + m ≤ n → ∀ j : Fin m,
    x j = ∑ i, cols m u p x j i • fam m u p x i
  | 0, _, _, _, _, j => j.elim0
  | m + 1, u, p, x, h, j => by
    cases j using Fin.cases with
    | zero =>
      have hp : p < n := by omega
      rw [cols_zero']
      have key : ∀ i : Fin n, out u p (x 0) i • fam (m + 1) u p x i =
          (if (i : ℕ) < p then ⟪u i, x 0⟫ • u i else 0) +
          (if i = ⟨p, hp⟩ then res u p (x 0) else 0) := by
        intro i
        by_cases h1 : (i : ℕ) < p
        · have h2 : i ≠ ⟨p, hp⟩ := by
            intro e; rw [e] at h1; simp at h1
          simp [out, h1, h2, fam_lt (m + 1) u p x i h1]
        · by_cases h2 : (i : ℕ) = p
          · have h3 : i = ⟨p, hp⟩ := Fin.ext h2
            rw [fam_p m u p x i h2, out_p u p (x 0) i h2, if_neg h1, if_pos h3, zero_add]
            exact res_eq_smul u p (x 0)
          · have h3 : i ≠ ⟨p, hp⟩ := fun e => h2 (by rw [e])
            simp [out, h1, h2, h3]
      rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib, Finset.sum_ite_eq',
        if_pos (Finset.mem_univ _), ← Finset.sum_filter]
      simp only [res]
      abel
    | succ j =>
      rw [cols_succ', fam]
      exact expand m _ (p + 1) (Fin.tail x) (by omega) j

lemma cols_upper : ∀ (m : ℕ) (u : Fin n → EuclideanSpace ℝ (Fin n)) (p : ℕ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin m) (i : Fin n),
    p + (j : ℕ) < i → cols m u p x j i = 0
  | 0, _, _, _, j, _, _ => j.elim0
  | m + 1, u, p, x, j, i, h => by
    cases j using Fin.cases with
    | zero =>
      rw [cols_zero']
      simp only [Fin.val_zero, Nat.add_zero] at h
      simp [out, show ¬ (i : ℕ) < p by omega, show (i : ℕ) ≠ p by omega]
    | succ j =>
      rw [cols_succ']
      exact cols_upper m _ (p + 1) _ j i (by simp only [Fin.val_succ] at h; omega)

lemma cols_diag : ∀ (m : ℕ) (u : Fin n → EuclideanSpace ℝ (Fin n)) (p : ℕ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin m) (i : Fin n),
    (i : ℕ) = p + j → 0 ≤ cols m u p x j i
  | 0, _, _, _, j, _, _ => j.elim0
  | m + 1, u, p, x, j, i, h => by
    cases j using Fin.cases with
    | zero =>
      rw [cols_zero']
      simp only [Fin.val_zero, Nat.add_zero] at h
      simp [out, h]
    | succ j =>
      rw [cols_succ']
      exact cols_diag m _ (p + 1) _ j i (by simp only [Fin.val_succ] at h; omega)

lemma inner_res (u : Fin n → EuclideanSpace ℝ (Fin n)) (p : ℕ) (hON : ON p u)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) (hk : (k : ℕ) < p) : ⟪u k, res u p x⟫ = 0 := by
  rw [res, inner_sub_right, inner_sum, Finset.sum_filter]
  have : ∀ i : Fin n, (if (i : ℕ) < p then ⟪u k, ⟪u i, x⟫ • u i⟫ else 0) =
      if i = k then ⟪u k, x⟫ else 0 := by
    intro i
    by_cases hi : (i : ℕ) < p
    · rw [if_pos hi, real_inner_smul_right, hON k i hk hi]
      by_cases e : i = k
      · subst e; simp
      · simp [e, Ne.symm e]
    · have : i ≠ k := fun e => hi (e ▸ hk)
      simp [hi, this]
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_ite_eq']
  simp

lemma ON_aug (u : Fin n → EuclideanSpace ℝ (Fin n)) (p : ℕ) (hON : ON p u)
    (x : EuclideanSpace ℝ (Fin n)) (hres : res u p x ≠ 0) : ON (p + 1) (aug u p x) := by
  intro i k hi hk
  have hnorm : ‖‖res u p x‖⁻¹ • res u p x‖ = 1 := norm_smul_inv_norm hres
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | hi' <;>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | hk'
  · simp only [aug, show (i : ℕ) ≠ p by omega, show (k : ℕ) ≠ p by omega, if_false]
    exact hON i k hi' hk'
  · have hik : i ≠ k := by intro e; subst e; omega
    simp only [aug, show (i : ℕ) ≠ p by omega, hk', if_false, if_true, hik]
    rw [real_inner_smul_right, inner_res u p hON x i hi', mul_zero]
  · have hik : i ≠ k := by intro e; subst e; omega
    simp only [aug, show (k : ℕ) ≠ p by omega, hi', if_false, if_true, hik]
    rw [real_inner_smul_left, real_inner_comm, inner_res u p hON x k hk', mul_zero]
  · have hik : i = k := Fin.ext (by omega)
    subst hik
    simp only [aug, hi', if_true]
    rw [real_inner_self_eq_norm_sq, hnorm]
    norm_num

lemma ON_fam : ∀ (m : ℕ) (u : Fin n → EuclideanSpace ℝ (Fin n)) (p : ℕ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)), ON p u → p + m ≤ n →
    (∀ (j : Fin m) (i : Fin n), (i : ℕ) = p + j → cols m u p x j i ≠ 0) →
    ON (p + m) (fam m u p x)
  | 0, _, _, _, h, _, _ => by simpa [fam] using h
  | m + 1, u, p, x, h, hpm, hd => by
    have hp : p < n := by omega
    have hres : res u p (x 0) ≠ 0 := by
      have h0 := hd 0 ⟨p, hp⟩ (by simp)
      rw [cols_zero', out_p u p (x 0) ⟨p, hp⟩ rfl] at h0
      exact norm_ne_zero_iff.1 h0
    rw [fam, show p + (m + 1) = p + 1 + m by omega]
    exact ON_fam m (aug u p (x 0)) (p + 1) (Fin.tail x) (ON_aug u p h (x 0) hres) (by omega)
      (fun j i hi => by
        have h1 := hd j.succ i (by simp only [Fin.val_succ]; omega)
        rwa [cols_succ'] at h1)

/-! Measurability -/

lemma meas_res (p : ℕ) :
    Measurable (fun z : (Fin n → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) =>
      res z.1 p z.2) := by
  have : Continuous (fun z : (Fin n → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) =>
      res z.1 p z.2) := by
    unfold res
    fun_prop
  exact this.measurable

lemma meas_out (p : ℕ) :
    Measurable (fun z : (Fin n → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) =>
      out z.1 p z.2) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  by_cases h1 : (i : ℕ) < p
  · simp only [out, h1, if_true]
    have : Continuous (fun z : (Fin n → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) =>
        ⟪z.1 i, z.2⟫) := by fun_prop
    exact this.measurable
  · by_cases h2 : (i : ℕ) = p
    · have e : ∀ c : (Fin n → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n),
          out c.1 p c.2 i = ‖res c.1 p c.2‖ := fun c => out_p _ _ _ i h2
      simp only [e]
      exact (meas_res p).norm
    · simp only [out, h1, h2, if_false]
      exact measurable_const

lemma meas_aug (p : ℕ) :
    Measurable (fun z : (Fin n → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) =>
      aug z.1 p z.2) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  by_cases h2 : (i : ℕ) = p
  · simp only [aug, h2, if_true]
    exact ((meas_res p).norm.inv).smul (meas_res p)
  · simp only [aug, h2, if_false]
    exact (measurable_pi_apply i).comp measurable_fst

lemma meas_cols (m : ℕ) : ∀ (p : ℕ),
    Measurable (fun z : (Fin n → EuclideanSpace ℝ (Fin n)) × (Fin m → EuclideanSpace ℝ (Fin n)) =>
      cols m z.1 p z.2) := by
  induction m with
  | zero =>
    intro p
    have : (fun z : (Fin n → EuclideanSpace ℝ (Fin n)) × (Fin 0 → EuclideanSpace ℝ (Fin n)) =>
        cols 0 z.1 p z.2) = fun _ => fun j => Fin.elim0 j := rfl
    rw [this]
    exact measurable_const
  | succ m ih =>
    intro p
    have hA : Measurable (fun z : (Fin n → EuclideanSpace ℝ (Fin n)) ×
        (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) => (z.1, z.2 0)) := by fun_prop
    have h0 := (meas_out (n := n) p).comp hA
    have h1 := (meas_aug (n := n) p).comp hA
    have h2 : Measurable (fun z : (Fin n → EuclideanSpace ℝ (Fin n)) ×
        (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) => Fin.tail z.2) := by
      unfold Fin.tail; fun_prop
    have h3 := (ih (p + 1)).comp (h1.prodMk h2)
    have h4 := fun j : Fin m => (measurable_pi_apply j).comp h3
    refine measurable_pi_lambda _ (fun j => ?_)
    cases j using Fin.cases with
    | zero =>
      have e : (fun z : (Fin n → EuclideanSpace ℝ (Fin n)) ×
          (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) => cols (m + 1) z.1 p z.2 0) =
          fun z => out z.1 p (z.2 0) := funext fun z => cols_zero' m z.1 p z.2
      rw [e]
      exact h0
    | succ j =>
      have e : (fun z : (Fin n → EuclideanSpace ℝ (Fin n)) ×
          (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) => cols (m + 1) z.1 p z.2 j.succ) =
          fun z => cols m (aug z.1 p (z.2 0)) (p + 1) (Fin.tail z.2) j :=
        funext fun z => cols_succ' m z.1 p z.2 j
      rw [e]
      exact h4 j





/-- Fubini step: if the conditional law of `G (a, ·)` is `σ` for a.e. `a`, the pair is a product. -/
lemma map_prod_of_ae {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : α → γ} {G : α × β → δ} (hF : Measurable F) (hG : Measurable G)
    {ρ : Measure γ} {σ : Measure δ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
    (hρ : μ.map F = ρ) (hσ : ∀ᵐ a ∂μ, ν.map (fun b => G (a, b)) = σ) :
    (μ.prod ν).map (fun z => (F z.1, G z)) = ρ.prod σ := by
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  have hm : Measurable (fun z : α × β => (F z.1, G z)) := (hF.comp measurable_fst).prodMk hG
  rw [Measure.map_apply hm (hs.prod ht)]
  have hS : MeasurableSet ((fun z : α × β => (F z.1, G z)) ⁻¹' (s ×ˢ t)) := hm (hs.prod ht)
  rw [Measure.prod_apply hS]
  have key : ∀ᵐ a ∂μ, ν (Prod.mk a ⁻¹' ((fun z : α × β => (F z.1, G z)) ⁻¹' (s ×ˢ t))) =
      (F ⁻¹' s).indicator (fun _ => σ t) a := by
    filter_upwards [hσ] with a ha
    by_cases h : F a ∈ s
    · rw [Set.indicator_of_mem (show a ∈ F ⁻¹' s from h), ← ha,
        Measure.map_apply (show Measurable (fun b => G (a, b)) from
        hG.comp measurable_prodMk_left) ht]
      congr 1
      ext b
      simp [h]
    · rw [Set.indicator_of_notMem (show a ∉ F ⁻¹' s from h)]
      have : Prod.mk a ⁻¹' ((fun z : α × β => (F z.1, G z)) ⁻¹' (s ×ˢ t)) = ∅ := by
        ext b; simp [h]
      rw [this, measure_empty]
  rw [lintegral_congr_ae key, lintegral_indicator_const (hF hs), ← hρ, Measure.map_apply hF hs,
    mul_comm]

lemma prob_eq_of_subsingleton {α : Type*} [MeasurableSpace α] [Subsingleton α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν := by
  ext s _
  rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  · have : s = univ := Set.eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
    simp [this]

/-- Transposing a doubly indexed product measure. -/
lemma pi_transpose {n : ℕ} (μ : Fin n → Fin n → Measure ℝ) [∀ i j, IsProbabilityMeasure (μ i j)] :
    (Measure.pi fun i => Measure.pi fun j => μ i j).map (fun A j i => A i j) =
      Measure.pi fun j => Measure.pi fun i => μ i j := by
  have hT : Measurable (fun (A : Fin n → Fin n → ℝ) (j : Fin n) (i : Fin n) => A i j) := by
    fun_prop
  refine (Measure.pi_eq_generateFrom
    (C := fun _ => Set.pi univ '' Set.pi univ fun _ => {s : Set ℝ | MeasurableSet s})
    (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun j => Measure.FiniteSpanningSetsIn.pi fun i => (μ i j).toFiniteSpanningSetsIn) ?_).symm
  intro s hs
  choose t ht hst using hs
  have hmeas : ∀ j i, MeasurableSet (t j i) := fun j i => ht j i (mem_univ _)
  have hpre : (fun (A : Fin n → Fin n → ℝ) (j : Fin n) (i : Fin n) => A i j) ⁻¹' (Set.pi univ s) =
      Set.pi univ fun i => Set.pi univ fun j => t j i := by
    ext A
    simp only [mem_preimage, mem_pi, mem_univ, forall_true_left, ← hst]
    exact ⟨fun h i j => h j i, fun h j i => h i j⟩
  rw [Measure.map_apply hT (MeasurableSet.univ_pi fun j => by
    rw [← hst j]; exact MeasurableSet.univ_pi (hmeas j)), hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← hst j, Measure.pi_pi]


/-! ## Gaussian columns -/

variable {n : ℕ}

noncomputable def gam (n : ℕ) (v : NNReal) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.pi fun _ : Fin n => gaussianReal 0 v).map (WithLp.toLp 2)

noncomputable def chi (v : NNReal) (k : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin k => gaussianReal 0 v).map fun z => Real.sqrt (∑ i, z i ^ 2)

noncomputable def fac (n : ℕ) (v : NNReal) (p : ℕ) (i : Fin n) : Measure ℝ :=
  if p < (i : ℕ) then Measure.dirac 0 else if (i : ℕ) = p then chi v (n - p) else gaussianReal 0 v

noncomputable def colLaw (n : ℕ) (v : NNReal) (p : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i : Fin n => fac n v p i

lemma meas_sqrt_sum (ι : Type*) [Fintype ι] :
    Measurable (fun z : ι → ℝ => Real.sqrt (∑ i, z i ^ 2)) := by
  fun_prop

instance chi_prob (v : NNReal) (k : ℕ) : IsProbabilityMeasure (chi v k) :=
  Measure.isProbabilityMeasure_map (meas_sqrt_sum (Fin k)).aemeasurable

instance fac_prob (n : ℕ) (v : NNReal) (p : ℕ) (i : Fin n) : IsProbabilityMeasure (fac n v p i) := by
  unfold fac; split_ifs <;> infer_instance

instance gam_prob (n : ℕ) (v : NNReal) : IsProbabilityMeasure (gam n v) :=
  Measure.isProbabilityMeasure_map (WithLp.measurable_toLp 2 (Fin n → ℝ)).aemeasurable

instance colLaw_prob (n : ℕ) (v : NNReal) (p : ℕ) : IsProbabilityMeasure (colLaw n v p) := by
  unfold colLaw; infer_instance

lemma pi_gauss_scale (v : NNReal) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (fun z i => Real.sqrt v * z i) =
      Measure.pi fun _ : Fin n => gaussianReal 0 v := by
  have h1 : (gaussianReal 0 1).map (fun x => Real.sqrt v * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
  rw [Measure.pi_map_pi (f := fun _ x => Real.sqrt v * x)
    (hμ := fun _ => by rw [h1]; infer_instance) (fun _ => (measurable_const_mul _).aemeasurable)]
  simp_rw [h1]

lemma gam_eq_onb (v : NNReal) (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    gam n v = (Measure.pi fun _ : Fin n => gaussianReal 0 v).map (fun z => ∑ i, z i • b i) := by
  set c := Real.sqrt v
  have hs : Measurable (fun z : Fin n → ℝ => fun i => c * z i) := by fun_prop
  have hsc : Measurable (fun x : EuclideanSpace ℝ (Fin n) => c • x) := by fun_prop
  have hb : Measurable (fun z : Fin n → ℝ => ∑ i, z i • b i) := by fun_prop
  have ht : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    WithLp.measurable_toLp 2 (Fin n → ℝ)
  rw [gam, ← pi_gauss_scale v, Measure.map_map ht hs, Measure.map_map hb hs]
  have e1 : (WithLp.toLp 2 ∘ fun z : Fin n → ℝ => fun i => c * z i) =
      (fun x : EuclideanSpace ℝ (Fin n) => c • x) ∘ WithLp.toLp 2 := by
    funext z; ext i; simp
  have e2 : ((fun z : Fin n → ℝ => ∑ i, z i • b i) ∘ fun z : Fin n → ℝ => fun i => c * z i) =
      (fun x : EuclideanSpace ℝ (Fin n) => c • x) ∘ (fun z => ∑ i, z i • b i) := by
    funext z; simp [Finset.smul_sum, smul_smul]
  rw [e1, e2, ← Measure.map_map hsc ht, ← Measure.map_map hsc hb, map_pi_eq_stdGaussian,
    ← stdGaussian_eq_map_pi_orthonormalBasis b]

/-! ## The law of one column -/

noncomputable def Tm (n p : ℕ) (z : Fin n → ℝ) : Fin n → ℝ := fun i =>
  if (i : ℕ) < p then z i
  else if (i : ℕ) = p then Real.sqrt (∑ k : {k : Fin n // ¬ (k : ℕ) < p}, z k ^ 2) else 0

lemma meas_Tm (p : ℕ) : Measurable (Tm n p) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  by_cases h1 : (i : ℕ) < p
  · simp only [Tm, h1, if_true]; exact measurable_pi_apply i
  · by_cases h2 : (i : ℕ) = p
    · have e : ∀ z : Fin n → ℝ, Tm n p z i =
          Real.sqrt (∑ k : {k : Fin n // ¬ (k : ℕ) < p}, z k ^ 2) := by
        intro z; simp only [Tm, if_neg h1, if_pos h2]
      simp only [e]
      fun_prop
    · simp only [Tm, h1, h2, if_false]; exact measurable_const

def eS (n p : ℕ) (hp : p ≤ n) : Fin (n - p) ≃ {i : Fin n // ¬ (i : ℕ) < p} where
  toFun k := ⟨⟨p + k, by omega⟩, by simp⟩
  invFun i := ⟨i.1 - p, by have := i.1.2; have := i.2; omega⟩
  left_inv k := by ext; simp
  right_inv i := by
    ext
    simp only
    have := i.2
    omega

lemma chi_apply_subtype (v : NNReal) (p : ℕ) (hp : p ≤ n) (B : Set ℝ) (hB : MeasurableSet B) :
    (Measure.pi fun _ : {i : Fin n // ¬ (i : ℕ) < p} => gaussianReal 0 v)
      {w | Real.sqrt (∑ k, w k ^ 2) ∈ B} = chi v (n - p) B := by
  have hmp := measurePreserving_piCongrLeft
    (fun _ : {i : Fin n // ¬ (i : ℕ) < p} => gaussianReal 0 v) (eS n p hp)
  have hmeas : MeasurableSet {w : {i : Fin n // ¬ (i : ℕ) < p} → ℝ |
      Real.sqrt (∑ k, w k ^ 2) ∈ B} := (meas_sqrt_sum _) hB
  rw [chi, Measure.map_apply (meas_sqrt_sum _) hB, ← hmp.measure_preimage hmeas.nullMeasurableSet]
  congr 1
  ext z
  simp only [mem_preimage, mem_setOf_eq]
  rw [← (eS n p hp).sum_comp]
  simp only [MeasurableEquiv.piCongrLeft_apply_apply]

lemma Tm_law (v : NNReal) (p : ℕ) (hp : p < n) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 v).map (Tm n p) = colLaw n v p := by
  refine (Measure.pi_eq fun A hA => ?_).symm
  rw [Measure.map_apply (meas_Tm p) (MeasurableSet.univ_pi hA)]
  set S1 : Set ({i : Fin n // (i : ℕ) < p} → ℝ) := Set.pi univ fun i => A i with hS1
  set S2 : Set ({i : Fin n // ¬ (i : ℕ) < p} → ℝ) :=
    {w | Real.sqrt (∑ k, w k ^ 2) ∈ A ⟨p, hp⟩ ∧
      ∀ i : {i : Fin n // ¬ (i : ℕ) < p}, p < (i : ℕ) → (0 : ℝ) ∈ A i} with hS2
  have hpre : Tm n p ⁻¹' Set.pi univ A =
      MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ) (fun i : Fin n => (i : ℕ) < p) ⁻¹'
        (S1 ×ˢ S2) := by
    ext z
    simp only [mem_preimage, mem_pi, mem_univ, true_implies, mem_prod, hS1, hS2, mem_setOf_eq,
      MeasurableEquiv.piEquivPiSubtypeProd_apply]
    constructor
    · intro h
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · have := h i; simpa [Tm, i.2] using this
      · have := h ⟨p, hp⟩; simpa [Tm] using this
      · have := h i
        simpa [Tm, show ¬ (i : ℕ) < p by omega, show (i : ℕ) ≠ p by omega] using this
    · rintro ⟨h1, h2, h3⟩ i
      by_cases hi : (i : ℕ) < p
      · simpa [Tm, hi] using h1 ⟨i, hi⟩
      · by_cases hi' : (i : ℕ) = p
        · have : i = ⟨p, hp⟩ := Fin.ext hi'
          subst this
          simpa [Tm] using h2
        · have := h3 ⟨i, hi⟩ (by simp only; omega)
          simpa [Tm, hi, hi'] using this
  have hS1m : MeasurableSet S1 := MeasurableSet.univ_pi fun i => hA i
  have hS2m : MeasurableSet S2 := by
    have : S2 = {w : {i : Fin n // ¬ (i : ℕ) < p} → ℝ | Real.sqrt (∑ k, w k ^ 2) ∈ A ⟨p, hp⟩} ∩
        {_w | ∀ i : {i : Fin n // ¬ (i : ℕ) < p}, p < (i : ℕ) → (0 : ℝ) ∈ A i} := by
      ext w; simp [hS2]
    rw [this]
    exact ((meas_sqrt_sum _) (hA _)).inter (MeasurableSet.const _)
  rw [hpre, (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => gaussianReal 0 v)
    (fun i : Fin n => (i : ℕ) < p)).measure_preimage (hS1m.prod hS2m).nullMeasurableSet,
    Measure.prod_prod, hS1, Measure.pi_pi,
    ← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin n => (i : ℕ) < p)
      (fun i => fac n v p i (A i))]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have := i.2
    simp [fac, show ¬ p < (i : ℕ) by omega, show (i : ℕ) ≠ p by omega]
  · let a0 : {i : Fin n // ¬ (i : ℕ) < p} := ⟨⟨p, hp⟩, by simp⟩
    rw [Fintype.prod_eq_mul_prod_compl a0]
    have hfa : fac n v p (a0 : Fin n) = chi v (n - p) := by simp [fac, a0]
    by_cases hC : ∀ i : {i : Fin n // ¬ (i : ℕ) < p}, p < (i : ℕ) → (0 : ℝ) ∈ A i
    · have hS2' : S2 = {w | Real.sqrt (∑ k, w k ^ 2) ∈ A ⟨p, hp⟩} := by
        ext w; simp only [hS2, mem_setOf_eq]; exact ⟨fun h => h.1, fun h => ⟨h, hC⟩⟩
      rw [hS2', chi_apply_subtype v p hp.le _ (hA _), hfa]
      have : ∏ i ∈ {a0}ᶜ, fac n v p (i : Fin n) (A i) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hne : i ≠ a0 := by simpa using hi
        have hlt : p < ((i : Fin n) : ℕ) := by
          have h1 := i.2
          have h2 : ((i : Fin n) : ℕ) ≠ p := fun e => hne (Subtype.ext (Fin.ext e))
          omega
        simp only [fac, hlt, if_true]
        exact Measure.dirac_apply_of_mem (hC i hlt)
      rw [this, mul_one]
    · have hS2' : S2 = ∅ := by
        ext w; simp only [hS2, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
        intro _; exact hC
      rw [hS2', measure_empty]
      push Not at hC
      obtain ⟨i, hi1, hi2⟩ := hC
      have hne : i ≠ a0 := by
        intro e; rw [e] at hi1; simp [a0] at hi1
      symm
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := i) (by simpa using hne) ?_)
      simp only [fac, hi1, if_true]
      rw [Measure.dirac_apply' _ (hA i)]
      simp [hi2]

lemma norm_onb_sum (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (w : Fin n → ℝ) :
    ‖∑ k, w k • b k‖ = Real.sqrt (∑ k, w k ^ 2) := by
  have : ∑ k, w k • b k = b.repr.symm (WithLp.toLp 2 w) := by
    rw [← b.sum_repr_symm]
  rw [this, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq]
  simp [sq_abs]

lemma out_comp_onb (u : Fin n → EuclideanSpace ℝ (Fin n)) (p : ℕ)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hb : ∀ i : Fin n, (i : ℕ) < p → b i = u i) (z : Fin n → ℝ) :
    out u p (∑ i, z i • b i) = Tm n p z := by
  have hin : ∀ i, ⟪b i, ∑ k, z k • b k⟫ = z i := fun i => b.orthonormal.inner_right_fintype z i
  funext i
  by_cases h1 : (i : ℕ) < p
  · simp only [out, Tm, if_pos h1]
    rw [← hb i h1, hin]
  · by_cases h2 : (i : ℕ) = p
    · rw [out_p u p _ i h2]
      simp only [Tm, if_neg h1, if_pos h2]
      have hres : res u p (∑ k, z k • b k) =
          ∑ k : Fin n, (if (k : ℕ) < p then 0 else z k) • b k := by
        rw [res, Finset.sum_filter]
        have : ∀ k : Fin n, (if (k : ℕ) < p then ⟪u k, ∑ k, z k • b k⟫ • u k else 0) =
            (if (k : ℕ) < p then z k else 0) • b k := by
          intro k
          by_cases hk : (k : ℕ) < p
          · rw [if_pos hk, if_pos hk, ← hb k hk, hin]
          · rw [if_neg hk, if_neg hk, zero_smul]
        rw [Finset.sum_congr rfl (fun k _ => this k), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : (k : ℕ) < p <;> simp [hk]
      rw [hres, norm_onb_sum]
      congr 1
      have : ∀ k : Fin n, (if (k : ℕ) < p then 0 else z k) ^ 2 =
          if ¬ (k : ℕ) < p then z k ^ 2 else 0 := by
        intro k; by_cases hk : (k : ℕ) < p <;> simp [hk]
      rw [Finset.sum_congr rfl (fun k _ => this k), ← Finset.sum_filter,
        Finset.sum_subtype (p := fun k : Fin n => ¬ (k : ℕ) < p) _ (fun k => by simp)]
    · simp [out, Tm, h1, h2]

lemma meas_out_u (u : Fin n → EuclideanSpace ℝ (Fin n)) (p : ℕ) : Measurable (out u p) := by
  have h : Measurable (fun x : EuclideanSpace ℝ (Fin n) => ((u, x) :
      (Fin n → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n))) := by fun_prop
  have h2 := (meas_out (n := n) p).comp h
  exact h2

lemma out_law (v : NNReal) (u : Fin n → EuclideanSpace ℝ (Fin n)) (p : ℕ) (hON : ON p u)
    (hp : p < n) : (gam n v).map (out u p) = colLaw n v p := by
  have hv : Orthonormal ℝ (({i : Fin n | (i : ℕ) < p} : Set (Fin n)).domRestrict u) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨k, hk⟩
    simp only [Set.domRestrict, Subtype.mk.injEq]
    exact hON i k hi hk
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (ι := Fin n) (by simp) hv
  have hb' : ∀ i : Fin n, (i : ℕ) < p → b i = u i := fun i hi => hb i hi
  have hmb : Measurable (fun z : Fin n → ℝ => ∑ i, z i • b i) := by fun_prop
  rw [gam_eq_onb v b, Measure.map_map (meas_out_u u p) hmb]
  have : out u p ∘ (fun z : Fin n → ℝ => ∑ i, z i • b i) = Tm n p :=
    funext (out_comp_onb u p b hb')
  rw [this, Tm_law v p hp]

lemma chi_zero (v : NNReal) (hv : v ≠ 0) (k : ℕ) (hk : 0 < k) : chi v k {0} = 0 := by
  haveI := nullSingletonClass_gaussianReal (μ := 0) hv
  rw [chi, Measure.map_apply (meas_sqrt_sum (Fin k)) (measurableSet_singleton 0)]
  apply measure_mono_null (t := Function.eval (⟨0, hk⟩ : Fin k) ⁻¹' {0})
  · intro z hz
    simp only [mem_preimage, mem_singleton_iff, Function.eval] at hz ⊢
    have h1 : ∑ i, z i ^ 2 = 0 := by
      have := Real.sqrt_eq_zero'.1 hz
      exact le_antisymm this (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (z i))).1 h1 ⟨0, hk⟩
      (Finset.mem_univ _)
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  · rw [← Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton 0),
      Measure.pi_map_eval]
    simp [measure_singleton]

lemma colLaw_eval (v : NNReal) (p : ℕ) (i : Fin n) :
    (colLaw n v p).map (Function.eval i) = fac n v p i := by
  rw [colLaw, Measure.pi_map_eval]
  simp

lemma res_ae (v : NNReal) (hv : v ≠ 0) (u : Fin n → EuclideanSpace ℝ (Fin n)) (p : ℕ)
    (hON : ON p u) (hp : p < n) : ∀ᵐ a ∂(gam n v), res u p a ≠ 0 := by
  rw [ae_iff]
  have hset : {a | ¬ res u p a ≠ 0} = out u p ⁻¹' (Function.eval (⟨p, hp⟩ : Fin n) ⁻¹' {0}) := by
    ext a; simp [out_p u p a ⟨p, hp⟩ rfl]
  rw [hset, ← Measure.map_apply (meas_out_u u p)
      ((measurable_pi_apply _) (measurableSet_singleton 0)),
    out_law v u p hON hp, ← Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton 0),
    colLaw_eval]
  simp only [fac, lt_irrefl, if_false, if_true]
  exact chi_zero v hv _ (by omega)

/-! ## Induction over the columns -/

lemma pfsa_apply {β : Type*} [MeasurableSpace β] (m : ℕ) (x : Fin (m + 1) → β) :
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => β) 0 x = (x 0, Fin.tail x) := by
  have h := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => β) 0).symm_apply_apply x
  set y := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => β) 0 x
  have hs : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => β) 0).symm y =
      Fin.insertNth 0 y.1 y.2 := rfl
  rw [hs, Fin.insertNth_zero'] at h
  rw [← h]
  simp [Fin.tail]

lemma pfsa_symm_apply {β : Type*} [MeasurableSpace β] (m : ℕ) (a : β) (f : Fin m → β) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => β) 0).symm (a, f) = Fin.cons a f := by
  have hs : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => β) 0).symm (a, f) =
      Fin.insertNth 0 a f := rfl
  rw [hs, Fin.insertNth_zero']

lemma meas_cols_u (m : ℕ) (u : Fin n → EuclideanSpace ℝ (Fin n)) (p : ℕ) :
    Measurable (cols m u p) := by
  have h : Measurable (fun x : Fin m → EuclideanSpace ℝ (Fin n) => ((u, x) :
      (Fin n → EuclideanSpace ℝ (Fin n)) × (Fin m → EuclideanSpace ℝ (Fin n)))) := by fun_prop
  have h2 := (meas_cols (n := n) m p).comp h
  exact h2

lemma cols_law (v : NNReal) (hv : v ≠ 0) (m : ℕ) : ∀ (u : Fin n → EuclideanSpace ℝ (Fin n))
    (p : ℕ), ON p u → p + m ≤ n →
    (Measure.pi fun _ : Fin m => gam n v).map (cols m u p) =
      Measure.pi fun j : Fin m => colLaw n v (p + j) := by
  induction m with
  | zero =>
    intro u p _ _
    haveI : IsProbabilityMeasure ((Measure.pi fun _ : Fin 0 => gam n v).map (cols 0 u p)) :=
      Measure.isProbabilityMeasure_map (meas_cols_u 0 u p).aemeasurable
    exact prob_eq_of_subsingleton _ _
  | succ m ih =>
    intro u p hON hpm
    have hp : p < n := by omega
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => EuclideanSpace ℝ (Fin n)) 0
      with he
    set e' := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℝ) 0 with he'
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gam n v) 0
    have hmp' := measurePreserving_piFinSuccAbove (fun j : Fin (m + 1) => colLaw n v (p + j)) 0
    set H : EuclideanSpace ℝ (Fin n) × (Fin m → EuclideanSpace ℝ (Fin n)) →
        (Fin n → ℝ) × (Fin m → Fin n → ℝ) :=
      fun z => (out u p z.1, cols m (aug u p z.1) (p + 1) z.2) with hH
    have hfac : cols (m + 1) u p = e'.symm ∘ H ∘ e := by
      funext x
      simp only [Function.comp, he, he', hH, pfsa_apply, pfsa_symm_apply]
      funext j
      cases j using Fin.cases with
      | zero => simp [cols_zero']
      | succ j => simp [cols_succ']
    have hF : Measurable (out u p) := meas_out_u u p
    have hA : Measurable (fun z : EuclideanSpace ℝ (Fin n) × (Fin m → EuclideanSpace ℝ (Fin n)) =>
        ((aug u p z.1, z.2) : (Fin n → EuclideanSpace ℝ (Fin n)) ×
          (Fin m → EuclideanSpace ℝ (Fin n)))) := by
      have h1 : Measurable (fun a : EuclideanSpace ℝ (Fin n) => ((u, a) :
          (Fin n → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n))) := by fun_prop
      have h2 := (meas_aug (n := n) p).comp h1
      exact (h2.comp measurable_fst).prodMk measurable_snd
    have hG : Measurable (fun z : EuclideanSpace ℝ (Fin n) × (Fin m → EuclideanSpace ℝ (Fin n)) =>
        cols m (aug u p z.1) (p + 1) z.2) := by
      have h3 := (meas_cols (n := n) m (p + 1)).comp hA
      exact h3
    have hHm : Measurable H := (hF.comp measurable_fst).prodMk hG
    have hstep : ((gam n v).prod (Measure.pi fun _ : Fin m => gam n v)).map H =
        (colLaw n v p).prod (Measure.pi fun j : Fin m => colLaw n v (p + 1 + j)) := by
      refine map_prod_of_ae hF hG (out_law v u p hON hp) ?_
      filter_upwards [res_ae v hv u p hON hp] with a ha
      exact ih (aug u p a) (p + 1) (ON_aug u p hON a ha) (by omega)
    have hT : (colLaw n v p).prod (Measure.pi fun j : Fin m => colLaw n v (p + 1 + j)) =
        (colLaw n v (p + ((0 : Fin (m + 1)) : ℕ))).prod
          (Measure.pi fun j : Fin m => colLaw n v (p + ((Fin.succAbove 0 j : Fin (m + 1)) : ℕ))) := by
      have hfun : (fun j : Fin m => colLaw n v (p + 1 + j)) =
          fun j : Fin m => colLaw n v (p + ((Fin.succAbove 0 j : Fin (m + 1)) : ℕ)) := by
        funext j
        simp only [Fin.succAbove_zero, Fin.val_succ]
        congr 1
        omega
      rw [hfun]
      rfl
    rw [hfac, ← Measure.map_map e'.symm.measurable (hHm.comp e.measurable),
      ← Measure.map_map hHm e.measurable, hmp.map_eq, hstep, hT, ← hmp'.map_eq,
      Measure.map_map e'.symm.measurable e'.measurable, e'.symm_comp_self, Measure.map_id]

/-! ## The matrix level -/

noncomputable def colsOf (A : Fin n → Fin n → ℝ) : Fin n → EuclideanSpace ℝ (Fin n) :=
  fun j => WithLp.toLp 2 (fun i => A i j)

noncomputable def R0 (A : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => cols n (fun _ => 0) 0 (colsOf A) j i

noncomputable def Q0 (A : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r k => fam n (fun _ => 0) 0 (colsOf A) k r

noncomputable def Lmat (n : ℕ) (v : NNReal) (i j : Fin n) : Measure ℝ :=
  if j < i then Measure.dirac 0
  else if j = i then
    (Measure.pi fun _ : Fin (n - i) => gaussianReal 0 v).map fun z => Real.sqrt (∑ k, z k ^ 2)
  else gaussianReal 0 v

lemma Lmat_eq (n : ℕ) (v : NNReal) (i j : Fin n) : Lmat n v i j = fac n v (0 + (j : ℕ)) i := by
  unfold Lmat fac
  by_cases h1 : j < i
  · have h1' : 0 + (j : ℕ) < i := by have : (j : ℕ) < i := h1; omega
    rw [if_pos h1, if_pos h1']
  · have h1' : ¬ 0 + (j : ℕ) < i := by
      intro h; exact h1 (show (j : ℕ) < i by omega)
    rw [if_neg h1, if_neg h1']
    by_cases h2 : j = i
    · subst h2
      rw [if_pos rfl, if_pos (by simp), Nat.zero_add]
      rfl
    · have h2' : ¬ (i : ℕ) = 0 + (j : ℕ) := by
        intro e; exact h2 (Fin.ext (by simp at e; omega))
      rw [if_neg h2, if_neg h2']

instance Lmat_prob (n : ℕ) (v : NNReal) (i j : Fin n) : IsProbabilityMeasure (Lmat n v i j) := by
  rw [Lmat_eq]; infer_instance

lemma meas_colsOf : Measurable (colsOf (n := n)) := by
  unfold colsOf
  refine measurable_pi_lambda _ (fun j => ?_)
  have h1 : Measurable (fun A : Fin n → Fin n → ℝ => fun i => A i j) := by fun_prop
  exact (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp h1

lemma R0_factor : (R0 (n := n)) =
    (fun (B : Fin n → Fin n → ℝ) (i j : Fin n) => B j i) ∘ cols n (fun _ => 0) 0 ∘ colsOf := rfl

lemma meas_R0 : Measurable (R0 (n := n)) := by
  rw [R0_factor]
  have hT : Measurable (fun (B : Fin n → Fin n → ℝ) (i j : Fin n) => B j i) := by fun_prop
  exact hT.comp ((meas_cols_u n (fun _ => 0) 0).comp meas_colsOf)

lemma colsOf_law (v : NNReal) :
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 v).map colsOf =
      Measure.pi fun _ : Fin n => gam n v := by
  have hfac : (colsOf (n := n)) = (fun (B : Fin n → Fin n → ℝ) j => WithLp.toLp 2 (B j)) ∘
      (fun (A : Fin n → Fin n → ℝ) (j i : Fin n) => A i j) := rfl
  have hT : Measurable (fun (A : Fin n → Fin n → ℝ) (j i : Fin n) => A i j) := by fun_prop
  have hL : Measurable (fun (B : Fin n → Fin n → ℝ) (j : Fin n) =>
      (WithLp.toLp 2 (B j) : EuclideanSpace ℝ (Fin n))) := by
    refine measurable_pi_lambda _ (fun j => ?_)
    exact (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (measurable_pi_apply j)
  rw [hfac, ← Measure.map_map hL hT, pi_transpose (fun _ _ => gaussianReal 0 v)]
  rw [Measure.pi_map_pi (f := fun _ => WithLp.toLp 2)
    (hμ := fun _ => by change SigmaFinite (gam n v); infer_instance)
    (fun _ => (WithLp.measurable_toLp 2 (Fin n → ℝ)).aemeasurable)]
  rfl

lemma R0_law (v : NNReal) (hv : v ≠ 0) :
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 v).map R0 =
      Measure.pi fun i => Measure.pi fun j => Lmat n v i j := by
  have hT : Measurable (fun (B : Fin n → Fin n → ℝ) (i j : Fin n) => B j i) := by fun_prop
  rw [R0_factor, ← Measure.map_map hT ((meas_cols_u n (fun _ => 0) 0).comp meas_colsOf),
    ← Measure.map_map (meas_cols_u n (fun _ => 0) 0) meas_colsOf, colsOf_law,
    cols_law v hv n (fun _ => 0) 0 (fun i _ hi _ => absurd hi (Nat.not_lt_zero _)) (by simp)]
  have hc : (fun j : Fin n => colLaw n v (0 + (j : ℕ))) =
      fun j : Fin n => Measure.pi fun i => fac n v (0 + (j : ℕ)) i := rfl
  rw [hc, pi_transpose (fun (j i : Fin n) => fac n v (0 + (j : ℕ)) i)]
  congr 1; funext i; congr 1; funext j
  rw [Lmat_eq]

lemma R0_upper (A : Fin n → Fin n → ℝ) : ∀ i j, j < i → R0 A i j = 0 := by
  intro i j h
  exact cols_upper n _ 0 _ j i (by have : (j : ℕ) < i := h; omega)

lemma R0_diag_nonneg (A : Fin n → Fin n → ℝ) (i : Fin n) : 0 ≤ R0 A i i :=
  cols_diag n _ 0 _ i i (by simp)

lemma R0_ae_pos (v : NNReal) (hv : v ≠ 0) :
    ∀ᵐ A ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 v),
      ∀ i, 0 < R0 A i i := by
  rw [ae_all_iff]
  intro i
  have hev : Measurable (fun B : Fin n → Fin n → ℝ => B i i) := by fun_prop
  have h0 : (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 v)
      (R0 ⁻¹' ((fun B : Fin n → Fin n → ℝ => B i i) ⁻¹' {0})) = 0 := by
    rw [← Measure.map_apply meas_R0 (hev (measurableSet_singleton 0)), R0_law v hv,
      ← Measure.map_apply hev (measurableSet_singleton 0)]
    have hcomp : (fun B : Fin n → Fin n → ℝ => B i i) =
        (Function.eval i : (Fin n → ℝ) → ℝ) ∘ (Function.eval i : (Fin n → Fin n → ℝ) → (Fin n → ℝ)) :=
      rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply i),
      Measure.pi_map_eval]
    simp only [measure_univ, Finset.prod_const_one, one_smul]
    rw [Measure.pi_map_eval]
    simp only [measure_univ, Finset.prod_const_one, one_smul]
    rw [Lmat_eq]
    simp only [fac, lt_irrefl, if_false, Nat.zero_add, if_true]
    exact chi_zero v hv _ (by omega)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with A hA
  refine lt_of_le_of_ne (R0_diag_nonneg A i) (Ne.symm ?_)
  simpa using hA

lemma QR_of_pos (A : Fin n → Fin n → ℝ) (hpos : ∀ i, R0 A i i ≠ 0) :
    Q0 A ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ Matrix.of A = Q0 A * Matrix.of (R0 A) := by
  have hON : ON (0 + n) (fam n (fun _ => 0) 0 (colsOf A)) :=
    ON_fam n (fun _ => 0) 0 (colsOf A) (fun i _ hi _ => absurd hi (Nat.not_lt_zero _)) (by simp)
      (fun j i hij => by
        have : i = j := Fin.ext (by simpa using hij)
        subst this
        exact hpos i)
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff']
    ext a b
    have h := hON a b (by simp) (by simp)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.transpose_apply,
      Matrix.conjTranspose_apply, Q0, Matrix.of_apply, star_trivial, Matrix.one_apply]
    rw [← h]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  · ext r j
    have hx := expand n (fun _ => 0) 0 (colsOf A) (by simp) j
    have := congrArg (fun y : EuclideanSpace ℝ (Fin n) => y r) hx
    simp only [colsOf, PiLp.toLp_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at this
    simp only [Matrix.of_apply, Matrix.mul_apply, Q0, R0, colsOf]
    rw [this]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-! ## The theorem -/

theorem main_proof : ∀ (n : ℕ) (v : NNReal), v ≠ 0 →
    let μ : Measure (Fin n → Fin n → ℝ) :=
      Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 v
    let ν : Measure (Fin n → Fin n → ℝ) :=
      Measure.pi fun i : Fin n => Measure.pi fun j : Fin n =>
        if j < i then Measure.dirac 0
        else if j = i then
          (Measure.pi fun _ : Fin (n - i) => gaussianReal 0 v).map
            fun z => Real.sqrt (∑ k, z k ^ 2)
        else gaussianReal 0 v
    (∀ᵐ A ∂μ, ∃ Q R : Matrix (Fin n) (Fin n) ℝ, Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        (∀ i j, j < i → R i j = 0) ∧ (∀ i, 0 < R i i) ∧ Matrix.of A = Q * R) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (M Q R : Ω → Matrix (Fin n) (Fin n) ℝ),
      P.map (fun ω i j => M ω i j) = μ →
      (∀ᵐ ω ∂P, Q ω ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ (∀ i j, j < i → R ω i j = 0) ∧
          (∀ i, 0 < R ω i i) ∧ M ω = Q ω * R ω) →
      P.map (fun ω i j => R ω i j) = ν := by
  intro n v hv μ ν
  have hμ : μ = Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 v := rfl
  have hν : ν = Measure.pi fun i => Measure.pi fun j => Lmat n v i j := rfl
  refine ⟨?_, ?_⟩
  · rw [hμ]
    filter_upwards [R0_ae_pos v hv] with A hA
    obtain ⟨hQ, hQR⟩ := QR_of_pos A (fun i => (hA i).ne')
    exact ⟨Q0 A, Matrix.of (R0 A), hQ, R0_upper A, hA, hQR⟩
  · intro Ω _ P _ M Q R hM hQR
    have hMm : AEMeasurable (fun ω i j => M ω i j) P := by
      by_contra h
      have h0 := Measure.map_of_not_aemeasurable h
      rw [hM, hμ] at h0
      have h1 := measure_univ (μ := Measure.pi fun _ : Fin n =>
        Measure.pi fun _ : Fin n => gaussianReal 0 v)
      rw [h0] at h1
      simp at h1
    have hae : ∀ᵐ ω ∂P, ∀ i, 0 < R0 (fun i j => M ω i j) i i := by
      have h := R0_ae_pos (n := n) v hv
      rw [← hμ, ← hM] at h
      exact ae_of_ae_map hMm h
    have heq : (fun ω i j => R ω i j) =ᵐ[P] R0 ∘ (fun ω i j => M ω i j) := by
      filter_upwards [hae, hQR] with ω h1 h2
      obtain ⟨hQω, hup, hpos, hMQR⟩ := h2
      obtain ⟨hQ0, hQR0⟩ := QR_of_pos (fun i j => M ω i j) (fun i => (h1 i).ne')
      have hRR := qr_unique hQω hQ0 hup (R0_upper _) hpos h1 hMQR hQR0
      funext i j
      exact congrFun (congrFun hRR i) j
    rw [Measure.map_congr heq, ← AEMeasurable.map_map_of_aemeasurable
      (meas_R0 (n := n)).aemeasurable hMm, hM, hμ, R0_law v hv, hν]

end QRP

theorem OMA.solution : type_of% @OMA.S_mo_338156.main := QRP.main_proof
