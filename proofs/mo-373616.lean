import OMAStatements.S_mo_373616
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Dimension.Finrank

open scoped BigOperators

open Matrix Finset

namespace OMA.Proof_mo_373616

open OMA.S_mo_373616

lemma toEuclideanLin_mul_apply {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    toEuclideanLin (A * B) v =
      toEuclideanLin A (toEuclideanLin B v) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

lemma inner_toEuclideanLin {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (toEuclideanLin M v) =
      inner ℝ (toEuclideanLin M.transpose u) v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

lemma spectralNorm_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ spectralNorm M :=
  norm_nonneg _

lemma norm_toEuclideanLin_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖toEuclideanLin M v‖ ≤ spectralNorm M * ‖v‖ :=
  ContinuousLinearMap.le_opNorm (toEuclideanLin M).toContinuousLinearMap v

lemma spectralNorm_le_of_norm_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ v, ‖toEuclideanLin M v‖ ≤ C * ‖v‖) :
    spectralNorm M ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC h

lemma norm_orthogonal_mul {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.transpose * Q = 1) (v : EuclideanSpace ℝ (Fin m)) :
    ‖toEuclideanLin Q v‖ = ‖v‖ := by
  have hsq : ‖toEuclideanLin Q v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_toEuclideanLin, ← toEuclideanLin_mul_apply, hQ]
    congr 1
    ext i
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma norm_transpose_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    ‖toEuclideanLin M.transpose u‖ ≤ spectralNorm M * ‖u‖ := by
  by_cases h0 : toEuclideanLin M.transpose u = 0
  · rw [h0, norm_zero]
    exact mul_nonneg (spectralNorm_nonneg M) (norm_nonneg u)
  · have hpos : 0 < ‖toEuclideanLin M.transpose u‖ := norm_pos_iff.mpr h0
    have hsq : ‖toEuclideanLin M.transpose u‖ ^ 2 ≤
        spectralNorm M * ‖u‖ * ‖toEuclideanLin M.transpose u‖ := by
      calc ‖toEuclideanLin M.transpose u‖ ^ 2
          = inner ℝ (toEuclideanLin M.transpose u) (toEuclideanLin M.transpose u) :=
            (real_inner_self_eq_norm_sq _).symm
        _ = inner ℝ u (toEuclideanLin M (toEuclideanLin M.transpose u)) :=
            (inner_toEuclideanLin M u _).symm
        _ ≤ ‖u‖ * ‖toEuclideanLin M (toEuclideanLin M.transpose u)‖ :=
            real_inner_le_norm _ _
        _ ≤ ‖u‖ * (spectralNorm M * ‖toEuclideanLin M.transpose u‖) :=
            mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le M _) (norm_nonneg u)
        _ = spectralNorm M * ‖u‖ * ‖toEuclideanLin M.transpose u‖ := by ring
    nlinarith

lemma norm_orthogonal_transpose_le {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.transpose * V = 1) (v : EuclideanSpace ℝ (Fin n)) :
    ‖toEuclideanLin V.transpose v‖ ≤ ‖v‖ := by
  have hspec : spectralNorm V ≤ 1 :=
    spectralNorm_le_of_norm_le V zero_le_one fun x => by
      rw [norm_orthogonal_mul hV, one_mul]
  calc ‖toEuclideanLin V.transpose v‖
      ≤ spectralNorm V * ‖v‖ := norm_transpose_le V v
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hspec (norm_nonneg v)
    _ = ‖v‖ := one_mul _

lemma spectralNorm_sub_le {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ) :
    spectralNorm (X - Y) ≤ spectralNorm X + spectralNorm Y := by
  refine spectralNorm_le_of_norm_le (X - Y)
    (add_nonneg (spectralNorm_nonneg X) (spectralNorm_nonneg Y)) fun v => ?_
  have hsub : toEuclideanLin (X - Y) v =
      toEuclideanLin X v - toEuclideanLin Y v := by
    ext i
    simp [Matrix.toLpLin_apply]
  rw [hsub]
  calc ‖toEuclideanLin X v - toEuclideanLin Y v‖
      ≤ ‖toEuclideanLin X v‖ + ‖toEuclideanLin Y v‖ := norm_sub_le _ _
    _ ≤ spectralNorm X * ‖v‖ + spectralNorm Y * ‖v‖ :=
        add_le_add (norm_toEuclideanLin_le X v) (norm_toEuclideanLin_le Y v)
    _ = (spectralNorm X + spectralNorm Y) * ‖v‖ := by ring

lemma rank_eq_finrank_range_toEuclideanLin {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    M.rank = Module.finrank ℝ (LinearMap.range (toEuclideanLin M)) := by
  let e : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] (Fin m → ℝ) :=
    WithLp.linearEquiv 2 ℝ (Fin m → ℝ)
  have hmap : Submodule.map (e : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] (Fin m → ℝ))
      (LinearMap.range (toEuclideanLin M)) = LinearMap.range M.mulVecLin := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨v.ofLp, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨toEuclideanLin M (WithLp.toLp 2 x), ⟨WithLp.toLp 2 x, rfl⟩, rfl⟩
  have hfin := LinearEquiv.finrank_map_eq e (LinearMap.range (toEuclideanLin M))
  rw [hmap] at hfin
  exact hfin

lemma rank_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A - B).rank ≤ A.rank + B.rank := by
  have hle : LinearMap.range (A - B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    have hEq : (A - B).mulVecLin x = A.mulVecLin x + B.mulVecLin (-x) := by
      simp [Matrix.mulVec_neg, sub_eq_add_neg]
    rw [hEq]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨-x, rfl⟩
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  change Module.finrank ℝ (LinearMap.range (A - B).mulVecLin) ≤
    Module.finrank ℝ (LinearMap.range A.mulVecLin) + Module.finrank ℝ (LinearMap.range B.mulVecLin)
  omega

lemma rank_truncDiag_le (m n r : ℕ) (σ : Fin (min m n) → ℝ) :
    (truncDiag m n r σ).rank ≤ r := by
  let ι : (Fin (min m r) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun z i => if h : (i : ℕ) < r then z ⟨i.1, lt_min i.2 h⟩ else 0
      map_add' := fun z₁ z₂ => by
        ext i; by_cases h : (i : ℕ) < r <;> simp [h]
      map_smul' := fun c z => by
        ext i; by_cases h : (i : ℕ) < r <;> simp [h] }
  have hsub : LinearMap.range (truncDiag m n r σ).mulVecLin ≤ LinearMap.range ι := by
    rintro y ⟨x, rfl⟩
    refine ⟨fun k => ((truncDiag m n r σ).mulVec x) ⟨k.1, lt_of_lt_of_le k.2 (min_le_left _ _)⟩, ?_⟩
    ext i
    dsimp [ι]
    by_cases hi : (i : ℕ) < r
    · rw [if_pos hi]
    · rw [if_neg hi]
      simp only [Matrix.mulVec, dotProduct, truncDiag, diagRect, Matrix.of_apply]
      symm
      refine sum_eq_zero fun j _ => ?_
      by_cases hij : (i : ℕ) = (j : ℕ)
      · rw [dif_pos hij, if_neg hi, zero_mul]
      · rw [dif_neg hij, zero_mul]
  have h1 : (truncDiag m n r σ).rank ≤ Module.finrank ℝ (LinearMap.range ι) :=
    Submodule.finrank_mono hsub
  have h2 : Module.finrank ℝ (LinearMap.range ι) ≤ Module.finrank ℝ (Fin (min m r) → ℝ) :=
    LinearMap.finrank_range_le ι
  rw [Module.finrank_fin_fun] at h2
  omega

lemma frobeniusNorm_le_sqrt_rank_mul_spectralNorm {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm M ≤ Real.sqrt (M.rank : ℝ) * spectralNorm M := by
  let K := LinearMap.range (toEuclideanLin M)
  let b := stdOrthonormalBasis ℝ K
  have hcol_sq : ∀ j : Fin n,
      (∑ i : Fin m, (M i j) ^ 2) =
        ∑ a : Fin (Module.finrank ℝ K),
          ‖inner ℝ (b a : EuclideanSpace ℝ (Fin m))
            (toEuclideanLin M (EuclideanSpace.single j (1 : ℝ)))‖ ^ 2 := by
    intro j
    let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1 : ℝ)
    have hMe : ∀ i : Fin m, (toEuclideanLin M ej).ofLp i = M i j := by
      intro i
      simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct, ej,
        PiLp.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq',
        mem_univ, ↓reduceIte]
    have hnorm : ‖toEuclideanLin M ej‖ ^ 2 = ∑ i : Fin m, (M i j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun i _ => ?_
      rw [hMe i, Real.norm_eq_abs, sq_abs]
    have hparseval := b.sum_sq_norm_inner_right ⟨toEuclideanLin M ej, ⟨ej, rfl⟩⟩
    rw [← hnorm]
    exact hparseval.symm
  have hsum_sq : (∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2) ≤
      (M.rank : ℝ) * (spectralNorm M) ^ 2 := by
    rw [sum_comm]
    simp_rw [hcol_sq]
    rw [sum_comm]
    have hrow : ∀ a : Fin (Module.finrank ℝ K),
        (∑ j : Fin n, ‖inner ℝ (b a : EuclideanSpace ℝ (Fin m))
          (toEuclideanLin M (EuclideanSpace.single j (1 : ℝ)))‖ ^ 2) ≤
        (spectralNorm M) ^ 2 := by
      intro a
      let ua : EuclideanSpace ℝ (Fin m) := (b a : EuclideanSpace ℝ (Fin m))
      have hterm : ∀ j : Fin n,
          inner ℝ ua (toEuclideanLin M (EuclideanSpace.single j (1 : ℝ))) =
            (toEuclideanLin M.transpose ua).ofLp j := by
        intro j
        rw [inner_toEuclideanLin]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          PiLp.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq',
          mem_univ, ↓reduceIte]
      have hsum_a : (∑ j : Fin n,
          ‖inner ℝ ua (toEuclideanLin M (EuclideanSpace.single j (1 : ℝ)))‖ ^ 2) =
          ‖toEuclideanLin M.transpose ua‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine sum_congr rfl fun j _ => by rw [hterm j]
      rw [hsum_a]
      have hle := norm_transpose_le M ua
      have hua : ‖ua‖ = 1 := b.orthonormal.1 a
      rw [hua, mul_one] at hle
      exact sq_le_sq' (by linarith [norm_nonneg (toEuclideanLin M.transpose ua),
        spectralNorm_nonneg M]) hle
    calc ∑ a : Fin (Module.finrank ℝ K), ∑ j : Fin n,
          ‖inner ℝ (b a : EuclideanSpace ℝ (Fin m))
            (toEuclideanLin M (EuclideanSpace.single j (1 : ℝ)))‖ ^ 2
        ≤ ∑ _a : Fin (Module.finrank ℝ K), (spectralNorm M) ^ 2 :=
          sum_le_sum fun a _ => hrow a
      _ = (Module.finrank ℝ K : ℝ) * (spectralNorm M) ^ 2 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (M.rank : ℝ) * (spectralNorm M) ^ 2 := by
          rw [rank_eq_finrank_range_toEuclideanLin]
  dsimp [frobeniusNorm]
  calc Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2)
      ≤ Real.sqrt ((M.rank : ℝ) * (spectralNorm M) ^ 2) := Real.sqrt_le_sqrt hsum_sq
    _ = Real.sqrt (M.rank : ℝ) * Real.sqrt ((spectralNorm M) ^ 2) :=
        Real.sqrt_mul (Nat.cast_nonneg _) _
    _ = Real.sqrt (M.rank : ℝ) * spectralNorm M := by
        rw [Real.sqrt_sq (spectralNorm_nonneg M)]

lemma diagRect_mulVec_apply (m n : ℕ) (d : Fin (min m n) → ℝ)
    (y : Fin n → ℝ) (i : Fin m) :
    (diagRect m n d).mulVec y i =
      if h : (i : ℕ) < min m n then d ⟨i.1, h⟩ * y ⟨i.1, lt_of_lt_of_le h (min_le_right _ _)⟩
      else 0 := by
  simp only [Matrix.mulVec, dotProduct, diagRect, Matrix.of_apply]
  by_cases h : (i : ℕ) < min m n
  · rw [dif_pos h]
    have hj : (i : ℕ) < n := lt_of_lt_of_le h (min_le_right _ _)
    rw [sum_eq_single ⟨i.1, hj⟩]
    · simp
    · intro j _ hne
      have hij : (i : ℕ) ≠ (j : ℕ) := fun heq => hne (Fin.ext heq.symm)
      rw [dif_neg hij, zero_mul]
    · intro hnot; exact absurd (mem_univ _) hnot
  · rw [dif_neg h]
    refine sum_eq_zero fun j _ => ?_
    have hij : (i : ℕ) ≠ (j : ℕ) := by omega
    rw [dif_neg hij, zero_mul]

lemma spectralNorm_svd_tail_le {m n r : ℕ}
    (A E : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin (min m n) → ℝ)
    (hA_rank : A.rank ≤ r)
    (hU : U.transpose * U = 1) (hV : V.transpose * V = 1)
    (hσ_nonneg : ∀ i, 0 ≤ σ i) (hσ_anti : Antitone σ)
    (hSVD : A + E = U * diagRect m n σ * V.transpose) :
    spectralNorm (A + E - U * truncDiag m n r σ * V.transpose) ≤ spectralNorm E := by
  let tail : Fin (min m n) → ℝ := fun i => if (i : ℕ) < r then 0 else σ i
  have hdiff : A + E - U * truncDiag m n r σ * V.transpose =
      U * diagRect m n tail * V.transpose := by
    rw [hSVD, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    simp only [Matrix.sub_apply, truncDiag, diagRect, Matrix.of_apply, tail]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · rw [dif_pos hij, dif_pos hij, dif_pos hij]
      by_cases hlt : (i : ℕ) < r <;> simp [hlt]
    · simp [hij]
  rw [hdiff]
  by_cases hr : r < min m n
  · let s := σ ⟨r, hr⟩
    have hs0 : 0 ≤ s := hσ_nonneg ⟨r, hr⟩
    have htail_ub : spectralNorm (U * diagRect m n tail * V.transpose) ≤ s := by
      refine spectralNorm_le_of_norm_le _ hs0 fun v => ?_
      rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, norm_orthogonal_mul hU]
      let y := toEuclideanLin V.transpose v
      have hsq : ‖toEuclideanLin (diagRect m n tail) y‖ ^ 2 ≤ (s * ‖y‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have hstep : (∑ i : Fin m, ‖(toEuclideanLin (diagRect m n tail) y).ofLp i‖ ^ 2) ≤
            ∑ i : Fin m, if h : (i : ℕ) < min m n then
              s ^ 2 * ‖y.ofLp ⟨i.1, lt_of_lt_of_le h (min_le_right _ _)⟩‖ ^ 2 else 0 := by
          refine sum_le_sum fun i _ => ?_
          rw [Matrix.toLpLin_apply, PiLp.toLp_apply, diagRect_mulVec_apply]
          by_cases hi : (i : ℕ) < min m n
          · rw [dif_pos hi, dif_pos hi, Real.norm_eq_abs, sq_abs, mul_pow,
              Real.norm_eq_abs, sq_abs]
            by_cases hlt : (i : ℕ) < r
            · dsimp [tail]; rw [if_pos hlt, zero_pow (by decide : 2 ≠ 0), zero_mul]
              positivity
            · dsimp [tail]; rw [if_neg hlt]
              have hle : σ ⟨i.1, hi⟩ ≤ s := hσ_anti (by show r ≤ i.1; omega)
              have hsq_le : (σ ⟨i.1, hi⟩) ^ 2 ≤ s ^ 2 :=
                sq_le_sq' (by linarith [hσ_nonneg ⟨i.1, hi⟩]) hle
              exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
          · rw [dif_neg hi, dif_neg hi]; simp
        have hsum_le : (∑ i : Fin m, if h : (i : ℕ) < min m n then
            s ^ 2 * ‖y.ofLp ⟨i.1, lt_of_lt_of_le h (min_le_right _ _)⟩‖ ^ 2 else 0) ≤
            ∑ j : Fin n, s ^ 2 * ‖y.ofLp j‖ ^ 2 := by
          let Sm : Finset (Fin m) := univ.filter fun i : Fin m => (i : ℕ) < min m n
          let T : Finset (Fin n) := univ.filter fun j : Fin n => (j : ℕ) < min m n
          have h2 : (∑ i : Fin m, if h : (i : ℕ) < min m n then
              s ^ 2 * ‖y.ofLp ⟨i.1, lt_of_lt_of_le h (min_le_right _ _)⟩‖ ^ 2 else 0) =
              ∑ j ∈ T, s ^ 2 * ‖y.ofLp j‖ ^ 2 := by
            have hfilt : (∑ i : Fin m, if h : (i : ℕ) < min m n then
                s ^ 2 * ‖y.ofLp ⟨i.1, lt_of_lt_of_le h (min_le_right _ _)⟩‖ ^ 2 else 0) =
                ∑ i ∈ Sm, if h : (i : ℕ) < min m n then
                  s ^ 2 * ‖y.ofLp ⟨i.1, lt_of_lt_of_le h (min_le_right _ _)⟩‖ ^ 2 else 0 := by
              symm
              refine sum_subset (filter_subset _ _) fun i _ hnot => ?_
              have hi : ¬ (i : ℕ) < min m n := by simpa [Sm] using hnot
              rw [dif_neg hi]
            rw [hfilt]
            refine sum_bij
              (fun i hi => ⟨i.1, lt_of_lt_of_le (mem_filter.mp hi).2 (min_le_right _ _)⟩)
              ?_ ?_ ?_ ?_
            · intro i hi
              simp only [T, mem_filter, mem_univ, true_and]
              exact (mem_filter.mp hi).2
            · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
            · intro j hj
              have hjm : (j : ℕ) < min m n := (mem_filter.mp hj).2
              exact ⟨⟨j.1, lt_of_lt_of_le hjm (min_le_left _ _)⟩,
                by simp only [Sm, mem_filter, mem_univ, true_and]; exact hjm, rfl⟩
            · intro i hi
              have him : (i : ℕ) < min m n := (mem_filter.mp hi).2
              rw [dif_pos him]
          rw [h2]
          exact sum_le_univ_sum_of_nonneg fun _ => by positivity
        rw [Finset.mul_sum]
        exact hstep.trans hsum_le
      have hle_y : ‖toEuclideanLin (diagRect m n tail) y‖ ≤ s * ‖y‖ := by
        nlinarith [norm_nonneg (toEuclideanLin (diagRect m n tail) y),
          mul_nonneg hs0 (norm_nonneg y)]
      exact hle_y.trans (mul_le_mul_of_nonneg_left (norm_orthogonal_transpose_le hV v) hs0)
    have hs_le_E : s ≤ spectralNorm E := by
      have hr1_n : r + 1 ≤ n := by omega
      have hr1_m : r + 1 ≤ m := by omega
      let pad : (Fin (r + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
        { toFun := fun c j => if h : (j : ℕ) < r + 1 then c ⟨j.1, h⟩ else 0
          map_add' := fun c₁ c₂ => by ext j; dsimp; split_ifs <;> simp
          map_smul' := fun a c => by ext j; dsimp; split_ifs <;> simp }
      let T : (Fin (r + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
        A.mulVecLin.comp (V.mulVecLin.comp pad)
      have hrange_le : LinearMap.range T ≤ LinearMap.range A.mulVecLin := by
        rintro y ⟨c, rfl⟩
        exact ⟨(V.mulVecLin.comp pad) c, rfl⟩
      have hker_ne : LinearMap.ker T ≠ ⊥ := by
        intro hbot
        have h1 := LinearMap.finrank_range_add_finrank_ker T
        rw [hbot, finrank_bot, add_zero, Module.finrank_fin_fun] at h1
        have h2 : Module.finrank ℝ (LinearMap.range T) ≤ A.rank := Submodule.finrank_mono hrange_le
        omega
      obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (pad c)
      let w : EuclideanSpace ℝ (Fin n) := toEuclideanLin V z
      have hAw : toEuclideanLin A w = 0 := by
        ext i
        have hTc : T c = 0 := LinearMap.mem_ker.mp hc_mem
        have hci := congrFun hTc i
        simpa [T, w, z, Matrix.toLpLin_apply, Matrix.mulVecLin_apply] using hci
      have hEw : toEuclideanLin E w =
          toEuclideanLin U (toEuclideanLin (diagRect m n σ) z) := by
        have hsum : toEuclideanLin (A + E) w =
            toEuclideanLin A w + toEuclideanLin E w := by
          ext i; simp [Matrix.toLpLin_apply]
        have hAE : toEuclideanLin (A + E) w =
            toEuclideanLin U (toEuclideanLin (diagRect m n σ) z) := by
          rw [hSVD, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
          dsimp [w]
          rw [← toEuclideanLin_mul_apply V.transpose V z, hV]
          congr 2
          ext j
          simp
        rw [← hAE, hsum, hAw, zero_add]
      have hz_sq : ‖z‖ ^ 2 = ∑ k : Fin (r + 1), (c k) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        let S : Finset (Fin n) := univ.filter fun j : Fin n => (j : ℕ) < r + 1
        have hsplit : (∑ j : Fin n, ‖z.ofLp j‖ ^ 2) = ∑ j ∈ S, ‖z.ofLp j‖ ^ 2 := by
          symm
          refine sum_subset (filter_subset _ _) fun j _ hnot => ?_
          have hj : ¬ (j : ℕ) < r + 1 := by simpa [S] using hnot
          dsimp [z, pad]
          rw [dif_neg hj]
          simp
        rw [hsplit]
        refine sum_bij (fun j hj => ⟨j.1, (mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
        · intro k _
          exact ⟨⟨k.1, by omega⟩,
            by simp only [S, mem_filter, mem_univ, true_and]; exact k.2, rfl⟩
        · intro j hj
          have hlt : (j : ℕ) < r + 1 := (mem_filter.mp hj).2
          dsimp [z, pad]
          rw [dif_pos hlt, sq_abs]
      have hw_norm : ‖w‖ = ‖z‖ := norm_orthogonal_mul hV z
      have hw_pos : 0 < ‖w‖ := by
        have hk0 : ∃ k : Fin (r + 1), c k ≠ 0 := by
          by_contra hnone
          push Not at hnone
          exact hc_ne (funext hnone)
        obtain ⟨k, hk⟩ := hk0
        have hsum_pos : 0 < ∑ j : Fin (r + 1), (c j) ^ 2 :=
          sum_pos' (fun _ _ => sq_nonneg _) ⟨k, mem_univ k, sq_pos_of_ne_zero hk⟩
        have hz_pos : 0 < ‖z‖ ^ 2 := by rwa [hz_sq]
        rw [hw_norm]
        nlinarith [norm_nonneg z]
      have hEw_lb : (s * ‖w‖) ^ 2 ≤ ‖toEuclideanLin E w‖ ^ 2 := by
        rw [hEw, norm_orthogonal_mul hU, mul_pow, hw_norm, hz_sq, EuclideanSpace.norm_sq_eq]
        let S : Finset (Fin m) := univ.filter fun i : Fin m => (i : ℕ) < r + 1
        have hsub_sum : (∑ i ∈ S, ‖(toEuclideanLin (diagRect m n σ) z).ofLp i‖ ^ 2) ≤
            ∑ i : Fin m, ‖(toEuclideanLin (diagRect m n σ) z).ofLp i‖ ^ 2 :=
          sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        have hS_eq : (∑ i ∈ S, ‖(toEuclideanLin (diagRect m n σ) z).ofLp i‖ ^ 2) =
            ∑ k : Fin (r + 1), (σ ⟨k.1, by omega⟩) ^ 2 * (c k) ^ 2 := by
          refine sum_bij (fun i hi => ⟨i.1, (mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact mem_univ _
          · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
          · intro k _
            exact ⟨⟨k.1, by omega⟩,
              by simp only [S, mem_filter, mem_univ, true_and]; exact k.2, rfl⟩
          · intro i hi
            have hlt : (i : ℕ) < r + 1 := (mem_filter.mp hi).2
            have him : (i : ℕ) < min m n := by omega
            rw [Matrix.toLpLin_apply, PiLp.toLp_apply, diagRect_mulVec_apply, dif_pos him,
              Real.norm_eq_abs, sq_abs, mul_pow]
            dsimp [z, pad]
            rw [dif_pos hlt]
        have hS_lb : s ^ 2 * ∑ k : Fin (r + 1), (c k) ^ 2 ≤
            ∑ k : Fin (r + 1), (σ ⟨k.1, by omega⟩) ^ 2 * (c k) ^ 2 := by
          rw [Finset.mul_sum]
          refine sum_le_sum fun k _ => ?_
          have hle : s ≤ σ ⟨k.1, by omega⟩ := hσ_anti (by show k.1 ≤ r; omega)
          have hsq : s ^ 2 ≤ (σ ⟨k.1, by omega⟩) ^ 2 :=
            sq_le_sq' (by linarith [hσ_nonneg ⟨k.1, by omega⟩]) hle
          exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        linarith
      have hEw_ub : ‖toEuclideanLin E w‖ ≤ spectralNorm E * ‖w‖ :=
        norm_toEuclideanLin_le E w
      have hEw_sq_ub : ‖toEuclideanLin E w‖ ^ 2 ≤ (spectralNorm E * ‖w‖) ^ 2 :=
        sq_le_sq' (by
          linarith [norm_nonneg (toEuclideanLin E w),
            mul_nonneg (spectralNorm_nonneg E) (norm_nonneg w)]) hEw_ub
      have hsq_le : (s * ‖w‖) ^ 2 ≤ (spectralNorm E * ‖w‖) ^ 2 := hEw_lb.trans hEw_sq_ub
      have hmul_le : s * ‖w‖ ≤ spectralNorm E * ‖w‖ := by
        nlinarith [mul_nonneg hs0 (norm_nonneg w), mul_nonneg (spectralNorm_nonneg E) (norm_nonneg w)]
      exact le_of_mul_le_mul_right hmul_le hw_pos
    exact htail_ub.trans hs_le_E
  · have hzero : diagRect m n tail = 0 := by
      ext i j
      simp only [diagRect, Matrix.of_apply, Matrix.zero_apply, tail]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · rw [dif_pos hij, if_pos (by omega : (i : ℕ) < r)]
      · rw [dif_neg hij]
    rw [hzero, Matrix.mul_zero, Matrix.zero_mul]
    have h0 : spectralNorm (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
      simp [spectralNorm]
    rw [h0]
    exact spectralNorm_nonneg E

lemma solution_proof : type_of% @OMA.S_mo_373616.main := by
  intro m n r A E U V σ hA_rank hU hV hσ_nonneg hσ_anti hSVD
  let Ahat_r := U * truncDiag m n r σ * V.transpose
  have htail := spectralNorm_svd_tail_le A E U V σ hA_rank hU hV hσ_nonneg hσ_anti hSVD
  have hspec_diff : spectralNorm (A - Ahat_r) ≤ 2 * spectralNorm E := by
    have hrewrite : A - Ahat_r = (A + E - Ahat_r) - E := by abel
    rw [hrewrite]
    linarith [spectralNorm_sub_le (A + E - Ahat_r) E]
  have hrank_Ahat_r : Ahat_r.rank ≤ r := by
    calc Ahat_r.rank
        = (U * truncDiag m n r σ * V.transpose).rank := rfl
      _ ≤ (U * truncDiag m n r σ).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (truncDiag m n r σ).rank := Matrix.rank_mul_le_right _ _
      _ ≤ r := rank_truncDiag_le m n r σ
  have hrank_diff : (A - Ahat_r).rank ≤ 2 * r := by
    have h := rank_sub_le A Ahat_r
    omega
  calc frobeniusNorm (A - Ahat_r)
      ≤ Real.sqrt ((A - Ahat_r).rank : ℝ) * spectralNorm (A - Ahat_r) :=
        frobeniusNorm_le_sqrt_rank_mul_spectralNorm (A - Ahat_r)
    _ ≤ Real.sqrt (2 * (r : ℝ)) * (2 * spectralNorm E) := by
        refine mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hrank_diff))
          hspec_diff (spectralNorm_nonneg _) (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt (2 * (r : ℝ)) * spectralNorm E := by ring

end OMA.Proof_mo_373616

theorem OMA.solution : type_of% @OMA.S_mo_373616.main :=
  OMA.Proof_mo_373616.solution_proof

