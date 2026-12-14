import OMAStatements.S_arxiv_2508_01163

/-!
Original Lean proof by @TheWaler (PR #6158). This revision replaces the manual
fourfold finite-sum expansion of the certified quadratic form with matrix
multiplication and dot-product identities. The original graph, integer certificate,
and spectral dimension argument are retained.

Disproof of the graph inertia conjecture from arXiv:2508.01163 (Akbari, Elphick, Kumar, Pragada):
  2 * nPos G <= nNeg G * (nNeg G + 1).

Counterexample: the 15-vertex graph W_5 of Hongzhang Chen and Jianxi Li
(Counterexamples to a conjecture on graph inertia, arXiv:2605.07196, Aug 2026),
formed from K_5 on vertices 0..4 and the Petersen graph KG(5, 2) on vertices 5..14
with cross-edges a_i ~ b_S iff i in S.

We exhibit 11 explicit integer vectors in Z^15 whose A(W_5)-Gram matrix is diagonal with
strictly positive entries (20, 10, 6, 18, 36, 60, 4, 12, 12, 36, 18). Projecting onto the
positive eigenspace of A(W_5) is therefore injective, giving 11 <= nPos W_5. Since positive
and negative eigenvalues are disjoint among the 15 eigenvalues, nNeg W_5 <= 4, contradicting
2 * nPos W_5 <= nNeg W_5 * (nNeg W_5 + 1) because 22 > 20.
-/


open Matrix SimpleGraph OMA.S_arxiv_2508_01163

def q1 : Fin 15 → ℕ × ℕ
  | ⟨5, _⟩ => (0, 1)
  | ⟨6, _⟩ => (0, 2)
  | ⟨7, _⟩ => (0, 3)
  | ⟨8, _⟩ => (0, 4)
  | ⟨9, _⟩ => (1, 2)
  | ⟨10, _⟩ => (1, 3)
  | ⟨11, _⟩ => (1, 4)
  | ⟨12, _⟩ => (2, 3)
  | ⟨13, _⟩ => (2, 4)
  | ⟨14, _⟩ => (3, 4)
  | _ => (0, 0)

def w5AdjBool (u v : Fin 15) : Bool :=
  if u.val < 5 then
    if v.val < 5 then
      u.val != v.val
    else
      let p := q1 v
      u.val == p.1 || u.val == p.2
  else
    if v.val < 5 then
      let p := q1 u
      v.val == p.1 || v.val == p.2
    else
      let pu := q1 u
      let pv := q1 v
      pu.1 != pv.1 && pu.1 != pv.2 && pu.2 != pv.1 && pu.2 != pv.2

lemma q2 : ∀ u v : Fin 15, w5AdjBool u v = true → w5AdjBool v u = true := by
  decide

lemma q3 : ∀ u : Fin 15, w5AdjBool u u ≠ true := by
  decide

def q4 : SimpleGraph (Fin 15) where
  Adj u v := w5AdjBool u v = true
  symm := ⟨fun u v h => q2 u v h⟩
  loopless := ⟨fun u h => q3 u h⟩

instance : DecidableRel q4.Adj := fun u v =>
  inferInstanceAs (Decidable (w5AdjBool u v = true))

def q5 : Fin 11 → Fin 15 → ℤ
  | ⟨0, _⟩ => ![1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨1, _⟩ => ![-1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | ⟨2, _⟩ => ![3, -3, 0, 0, 0, 0, 1, 1, 1, -1, -1, -1, 0, 0, 0]
  | ⟨3, _⟩ => ![3, 3, -6, 0, 0, 2, -1, 1, 1, -1, 1, 1, -2, -2, 0]
  | ⟨4, _⟩ => ![3, 3, 3, -9, 0, 2, 2, -2, 1, 2, -2, 1, -2, 1, -3]
  | ⟨5, _⟩ => ![3, 3, 3, 3, -12, 2, 2, 2, -3, 2, 2, -3, 2, -3, -3]
  | ⟨6, _⟩ => ![0, 0, 0, 0, 0, 1, 0, -1, 0, -1, 0, 0, 1, 0, 0]
  | ⟨7, _⟩ => ![0, 0, 0, 0, 0, 1, -2, 1, 0, 1, -2, 0, 1, 0, 0]
  | ⟨8, _⟩ => ![0, 0, 0, 0, 0, 1, 0, 1, -2, -1, 0, 0, -1, 2, 0]
  | ⟨9, _⟩ => ![0, 0, 0, 0, 0, 1, -2, -1, 2, 1, 2, -4, -1, 2, 0]
  | ⟨10, _⟩ => ![0, 0, 0, 0, 0, 1, 1, -1, -1, 1, -1, -1, -1, -1, 3]

def q6 : Fin 11 → ℤ :=
  ![20, 10, 6, 18, 36, 60, 4, 12, 12, 36, 18]

lemma q7 (k : Fin 11) : (0 : ℝ) < (q6 k : ℝ) := by
  have h : (0 : ℤ) < q6 k := by fin_cases k <;> decide
  exact_mod_cast h

def q8 (i j : Fin 11) : ℤ :=
  ∑ v : Fin 15, ∑ u : Fin 15, if w5AdjBool u v then q5 i u * q5 j v else 0

lemma q9 (i j : Fin 11) :
    q8 i j = if i = j then q6 i else 0 := by
  revert i j
  decide

noncomputable def q10 : (Fin 11 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 15) where
  toFun c := WithLp.toLp 2 (fun u => ∑ k : Fin 11, c k * (q5 k u : ℝ))
  map_add' c₁ c₂ := by
    ext u
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    ext u
    simp [Finset.mul_sum, mul_assoc]

lemma q11 (c : Fin 11 → ℝ) :
    inner ℝ (q10 c) (Matrix.toEuclideanLin (q4.adjMatrix ℝ) (q10 c)) =
      ∑ k : Fin 11, (q6 k : ℝ) * (c k) ^ 2 := by
  let B : Matrix (Fin 11) (Fin 15) ℝ := fun i j => q5 i j
  have hG : B * q4.adjMatrix ℝ * Bᵀ = diagonal (fun i => (q6 i : ℝ)) := by
    ext i j
    have h := q9 i j
    simp only [Matrix.mul_apply, Finset.sum_mul, adjMatrix_apply, transpose_apply, mul_boole, ite_mul,
      zero_mul]
    simp only [B, diagonal_apply, q8] at h ⊢
    exact_mod_cast h
  have hL : (q10 c).ofLp = Bᵀ *ᵥ c := by
    ext u
    change (∑ k : Fin 11, c k * (q5 k u : ℝ)) = ∑ k : Fin 11, (q5 k u : ℝ) * c k
    simp only [mul_comm]
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Matrix.ofLp_toEuclideanLin_apply, hL, dotProduct_comm, Matrix.dotProduct_mulVec,
    Matrix.vecMul_mulVec, transpose_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hG]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma q12 (v : EuclideanSpace ℝ (Fin 15)) :
    inner ℝ v (Matrix.toEuclideanLin (q4.adjMatrix ℝ) v) =
      ∑ i : Fin 15,
        (q4.isHermitian_adjMatrix ℝ).eigenvalues i *
          (inner ℝ ((q4.isHermitian_adjMatrix ℝ).eigenvectorBasis i) v) ^ 2 := by
  let hA := q4.isHermitian_adjMatrix ℝ
  let b := hA.eigenvectorBasis
  let ev := hA.eigenvalues
  have hv : v = ∑ i : Fin 15, (inner ℝ (b i) v) • b i := (b.sum_repr' v).symm
  have hAv : Matrix.toEuclideanLin (q4.adjMatrix ℝ) v =
      ∑ i : Fin 15, (ev i * inner ℝ (b i) v) • b i := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    have heig : Matrix.toEuclideanLin (q4.adjMatrix ℝ) (b i) = ev i • b i := by
      ext u
      have := congrFun (hA.mulVec_eigenvectorBasis i) u
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, b, ev] using this
    rw [heig, smul_smul, mul_comm]
  have hEq : inner ℝ v (Matrix.toEuclideanLin (q4.adjMatrix ℝ) v) =
      inner ℝ (∑ i : Fin 15, (inner ℝ (b i) v) • b i)
        (∑ j : Fin 15, (ev j * inner ℝ (b j) v) • b j) := by
    rw [← hv, ← hAv]
  rw [hEq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · have hbi : inner ℝ (b i) (b i) = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]
      norm_num
    rw [inner_smul_left, inner_smul_right, hbi]
    simp only [conj_trivial, mul_one]
    ring
  · intro j _ hji
    rw [inner_smul_left, inner_smul_right, b.orthonormal.2 (Ne.symm hji)]
    simp
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma q13 : 11 ≤ nPos q4 := by
  let hA := q4.isHermitian_adjMatrix ℝ
  let b := hA.eigenvectorBasis
  let ev := hA.eigenvalues
  let P := {i : Fin 15 // 0 < ev i}
  let Φ : (Fin 11 → ℝ) →ₗ[ℝ] (P → ℝ) :=
    { toFun := fun c i => inner ℝ (b i.1) (q10 c)
      map_add' := fun c₁ c₂ => by
        ext i; simp [map_add, inner_add_right]
      map_smul' := fun r c => by
        ext i; simp [map_smul, inner_smul_right] }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hle : inner ℝ (q10 c) (Matrix.toEuclideanLin (q4.adjMatrix ℝ) (q10 c)) ≤ 0 := by
      rw [q12]
      refine Finset.sum_nonpos fun i _ => ?_
      by_cases hi : 0 < ev i
      · have h0 : inner ℝ ((q4.isHermitian_adjMatrix ℝ).eigenvectorBasis i) (q10 c) = 0 :=
          congrFun hc ⟨i, hi⟩
        rw [h0]
        simp
      · have hle0 : (q4.isHermitian_adjMatrix ℝ).eigenvalues i ≤ 0 := le_of_not_gt hi
        exact mul_nonpos_of_nonpos_of_nonneg hle0 (sq_nonneg _)
    rw [q11] at hle
    have hge : 0 ≤ ∑ k : Fin 11, (q6 k : ℝ) * (c k) ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (q7 k).le (sq_nonneg _)
    have hzero : ∑ k : Fin 11, (q6 k : ℝ) * (c k) ^ 2 = 0 := le_antisymm hle hge
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (q7 k).le (sq_nonneg (c k))).mp hzero
    ext k
    have hk := hall k (Finset.mem_univ k)
    rcases mul_eq_zero.mp hk with hd | hsq
    · exact absurd hd (q7 k).ne'
    · exact sq_eq_zero_iff.mp hsq
  have hfin := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_pi, Fintype.card_fin] at hfin
  have hcard : Fintype.card P = nPos q4 := by
    unfold nPos P
    exact Fintype.card_subtype _
  omega

lemma d : ¬ (type_of% @main) := by
  intro h
  have h15 := h 15 q4
  have hpos := q13
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin 15 => 0 < (q4.isHermitian_adjMatrix ℝ).eigenvalues i)
      (Finset.univ.filter fun i : Fin 15 => (q4.isHermitian_adjMatrix ℝ).eigenvalues i < 0) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    linarith
  have hsum : nPos q4 + nNeg q4 ≤ 15 := by
    unfold nPos nNeg
    rw [← Finset.card_union_of_disjoint hdisj]
    exact le_trans (Finset.card_le_univ _) (by simp)
  have hneg : nNeg q4 ≤ 4 := by omega
  nlinarith


theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2508_01163.main) := d
