import OMAStatements.S_mo_432785

open OMA.S_mo_432785

namespace OMA.P_mo_432785

lemma trace_eq_rank {n : ℕ} (S : Mat n) (h : S * S = S) : S.trace = (S.rank : ℝ) := by
  have hi : IsIdempotentElem (Matrix.toLin' S) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hi).trace, Matrix.rank, Matrix.toLin'_apply']

lemma sum_sq_eq_trace {n : ℕ} (S : Mat n) (hT : S.transpose = S) (h : S * S = S) :
    ∑ i, ∑ j, S i j ^ 2 = S.trace := by
  conv_rhs => rw [← h]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have := congrFun (congrFun hT i) j
  simp only [Matrix.transpose_apply] at this
  rw [this]; ring

lemma diag_bounds {n : ℕ} (T : Mat n) (hT : T.transpose = T) (h : T * T = T) (i : Fin n) :
    0 ≤ T i i ∧ T i i ≤ 1 := by
  have hii : T i i = ∑ j, T i j ^ 2 := by
    conv_lhs => rw [← h]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun hT i) j
    simp only [Matrix.transpose_apply] at this
    rw [this]; ring
  have h0 : 0 ≤ T i i := by
    rw [hii]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1 : T i i ^ 2 ≤ ∑ j, T i j ^ 2 :=
    Finset.single_le_sum (f := fun j => T i j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← hii] at h1
  exact ⟨h0, by nlinarith⟩

lemma sum_ind {n k : ℕ} (hk : k ≤ n) :
    ∑ i : Fin n, (if i.val < k then (1 : ℝ) else 0) = k := by
  rw [Finset.sum_boole, Fin.card_filter_val_lt]
  simp [Nat.min_eq_right hk]

lemma fan {n k : ℕ} (hk : k ≤ n) (μ t : Fin n → ℝ) (hμ : Antitone μ)
    (h0 : ∀ i, 0 ≤ t i) (h1 : ∀ i, t i ≤ 1) (hs : ∑ i, t i = k) :
    ∑ i, μ i * t i ≤ ∑ i, μ i * (if i.val < k then (1 : ℝ) else 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set c := μ ⟨min k (n - 1), by omega⟩ with hc
  have key : ∀ i, 0 ≤ (μ i - c) * ((if i.val < k then (1 : ℝ) else 0) - t i) := by
    intro i
    have hi := i.isLt
    split_ifs with hik
    · have : c ≤ μ i := hμ (show (i : ℕ) ≤ min k (n - 1) by omega)
      exact mul_nonneg (by linarith) (by linarith [h1 i])
    · have : μ i ≤ c := hμ (show min k (n - 1) ≤ (i : ℕ) by omega)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [h0 i])
  have hsum := Finset.sum_nonneg (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => key i)
  have expand : ∑ i, (μ i - c) * ((if i.val < k then (1 : ℝ) else 0) - t i)
      = ∑ i, μ i * (if i.val < k then (1 : ℝ) else 0) - ∑ i, μ i * t i
        - (c * ∑ i : Fin n, (if i.val < k then (1 : ℝ) else 0) - c * ∑ i, t i) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [sum_ind hk, hs] at expand
  linarith

end OMA.P_mo_432785

open OMA.P_mo_432785
theorem OMA.solution : type_of% @OMA.S_mo_432785.main := by
  intro n k a b P Q w hk hw0 hw1 hP hQ
  classical
  set A : Mat n := w • P + (1 - w) • Q with hAdef
  have hAT : A.transpose = A := by
    rw [hAdef, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, hP.1, hQ.1]
  have hAH : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hAT
  have hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hAH
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  set bs := hSym.eigenvectorBasis hn with hbs
  set μ := hSym.eigenvalues hn with hμ
  set U : Mat n := Matrix.of fun i j => bs j i with hU
  have horth : ∀ j l, ∑ i, bs j i * bs l i = if j = l then 1 else 0 := by
    intro j l
    have h := orthonormal_iff_ite.mp bs.orthonormal j l
    rw [← h, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have heig : ∀ j, Matrix.mulVec A (bs j : Fin n → ℝ) = μ j • (bs j : Fin n → ℝ) := by
    intro j
    have h2 : Matrix.mulVec A (bs j : Fin n → ℝ)
        = WithLp.ofLp ((RCLike.ofReal (μ j) : ℝ) • bs j) :=
      congrArg WithLp.ofLp (hSym.apply_eigenvectorBasis hn j)
    rw [h2, WithLp.ofLp_smul, RCLike.ofReal_real_eq_id, id]
  have hAU : A * U = U * Matrix.diagonal μ := by
    ext i j
    rw [Matrix.mul_diagonal]
    have := congrFun (heig j) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    simp only [Matrix.mul_apply, hU, Matrix.of_apply]
    rw [this]; ring
  have hUtU : U.transpose * U = 1 := by
    ext j l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hU, Matrix.of_apply, Matrix.one_apply]
    exact horth j l
  have hUUt : U * U.transpose = 1 := mul_eq_one_comm.mp hUtU
  have hDiag : U.transpose * A * U = Matrix.diagonal μ := by
    rw [Matrix.mul_assoc, hAU, ← Matrix.mul_assoc, hUtU, Matrix.one_mul]
  have hAeq : A = U * Matrix.diagonal μ * U.transpose := by
    rw [← hAU, Matrix.mul_assoc, hUUt, Matrix.mul_one]
  have hdetU : IsUnit U.det := Matrix.isUnit_det_of_right_inverse hUUt
  have hdetUt : IsUnit U.transpose.det := Matrix.isUnit_det_of_right_inverse hUtU
  have hinner : ∀ S : Mat n, S.transpose = S →
      ∑ i, ∑ j, A i j * S i j = ∑ i, μ i * (U.transpose * S * U) i i := by
    intro S hST
    have h1 : ∑ i, ∑ j, A i j * S i j = (A * S).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have := congrFun (congrFun hST j) i
      simp only [Matrix.transpose_apply] at this
      rw [this]
    have h2 : (U * Matrix.diagonal μ * U.transpose * S).trace
        = (Matrix.diagonal μ * (U.transpose * S * U)).trace := by
      simp only [Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm U, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [h1, hAeq, h2]
    simp [Matrix.trace, Matrix.diagonal_mul]
  have hcost : ∀ S : Mat n, cost P Q w S =
      ∑ i, ∑ j, (w * P i j ^ 2 + (1 - w) * Q i j ^ 2) + ∑ i, ∑ j, S i j ^ 2
        - 2 * ∑ i, ∑ j, A i j * S i j := by
    intro S
    simp only [cost, sqDistance, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hAdef, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  refine ⟨U, μ, hUtU, hUUt, hSym.eigenvalues_antitone hn, hDiag, ?_⟩
  dsimp only
  set R := U * Matrix.diagonal (fun i : Fin n => if i.val < k then (1 : ℝ) else 0) *
    U.transpose with hR
  have hRT : R.transpose = R := by
    simp only [hR, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hRR : R * R = R := by
    have e1 : R * R = U * (Matrix.diagonal (fun i : Fin n => if i.val < k then (1 : ℝ) else 0) *
        (U.transpose * U) *
        Matrix.diagonal (fun i : Fin n => if i.val < k then (1 : ℝ) else 0)) * U.transpose := by
      simp only [hR, Matrix.mul_assoc]
    have hee : (fun i : Fin n => (if i.val < k then (1 : ℝ) else 0) *
        (if i.val < k then (1 : ℝ) else 0)) = fun i => if i.val < k then 1 else 0 := by
      funext i; split_ifs <;> norm_num
    rw [e1, hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal, hee]
  have hRrank : R.rank = k := by
    rw [hR, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdetUt,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdetU, Matrix.rank_diagonal,
      Fintype.card_subtype]
    have : (Finset.univ.filter fun i : Fin n => (if i.val < k then (1 : ℝ) else 0) ≠ 0)
        = Finset.univ.filter fun i : Fin n => i.val < k := by
      apply Finset.filter_congr
      intro i _
      split_ifs with h <;> simp [h]
    rw [this, Fin.card_filter_val_lt, Nat.min_eq_right hk]
  -- projections: sum of squares equals k
  have hsq : ∀ S : Mat n, IsProjection S k → ∑ i, ∑ j, S i j ^ 2 = k := by
    intro S hS
    rw [sum_sq_eq_trace S hS.1 hS.2.1, trace_eq_rank S hS.2.1, hS.2.2]
  have hRproj : IsProjection R k := ⟨hRT, hRR, hRrank⟩
  refine ⟨hRproj, fun S hS => ?_⟩
  -- value at R
  have hAR : ∑ i, ∑ j, A i j * R i j
      = ∑ i, μ i * (if i.val < k then (1 : ℝ) else 0) := by
    rw [hinner R hRT]
    have e2 : U.transpose * R * U = (U.transpose * U) *
        Matrix.diagonal (fun i : Fin n => if i.val < k then (1 : ℝ) else 0) *
        (U.transpose * U) := by
      simp only [hR, Matrix.mul_assoc]
    rw [e2, hUtU, Matrix.one_mul, Matrix.mul_one]
    simp [Matrix.diagonal_apply_eq]
  -- value at S
  set T := U.transpose * S * U with hTdef
  have hTT : T.transpose = T := by
    simp only [hTdef, Matrix.transpose_mul, Matrix.transpose_transpose, hS.1, Matrix.mul_assoc]
  have hTsq : T * T = T := by
    have e3 : T * T = U.transpose * (S * (U * U.transpose) * S) * U := by
      simp only [hTdef, Matrix.mul_assoc]
    rw [e3, hUUt, Matrix.mul_one, hS.2.1]
  have hTtr : ∑ i, T i i = k := by
    have : T.trace = S.trace := by
      rw [hTdef, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUUt, Matrix.one_mul]
    rw [trace_eq_rank S hS.2.1, hS.2.2] at this
    simpa [Matrix.trace] using this
  have hAS : ∑ i, ∑ j, A i j * S i j = ∑ i, μ i * T i i := hinner S hS.1
  have hF := fan hk μ (fun i => T i i) (hSym.eigenvalues_antitone hn)
    (fun i => (diag_bounds T hTT hTsq i).1) (fun i => (diag_bounds T hTT hTsq i).2) hTtr
  rw [hcost R, hcost S, hsq R hRproj, hsq S hS, hAR, hAS]
  linarith
