import OMAStatements.S_mo_387302
/- References:
user3095304, Stability of matrix equation, MathOverflow (2021), https://mathoverflow.net/questions/387302/stability-of-matrix-equation
Samuel Schechter, On the Inversion of Certain Matrices (1959), Cauchy inverse row-sum argument explained in Tom Alberts, Cauchy Determinant Formula, https://xanadu.math.utah.edu/~alberts/notes/cauchy-determinant-formula/c_det_formula/
-/

-- Problem: Stability of matrix equation
-- Upstream: formal-conjectures statements/mo-387302.lean:0 (declaration OMA.S_mo_387302.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


open scoped Matrix Matrix.Norms.L2Operator BigOperators
open Matrix

namespace OMA.Mo387302

lemma spec_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    OMA.S_mo_387302.specNorm A = ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  rfl

lemma norm_action {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℝ m)‖ ≤
      ‖A‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ := by
  rw [l2_opNorm_def]
  exact ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A).le_opNorm
      (WithLp.toLp 2 x)

lemma norm_bound_action {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ x : n → ℝ, ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℝ m)‖ ≤
      b * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖) : ‖A‖ ≤ b := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro x
  change ‖Matrix.toEuclideanLin A x‖ ≤ b * ‖x‖
  simpa only [toEuclideanLin_apply, WithLp.toLp_ofLp] using h x.ofLp

lemma norm_transpose {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]

lemma norm_one_le' {n : Type} [Fintype n] [DecidableEq n] : ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
  apply norm_bound_action _ 1 zero_le_one
  simp

def select {m n : Type} [DecidableEq n] (e : m ↪ n) : Matrix m n ℝ :=
  Matrix.of fun i j => if e i = j then 1 else 0

lemma select_mul {m n k : Type} [Fintype n] [DecidableEq n]
    (e : m ↪ n) (A : Matrix n k ℝ) :
    select e * A = A.submatrix e id := by
  ext i j
  simp [select, mul_apply]

lemma mul_select_transpose {m n k : Type} [Fintype n] [DecidableEq n]
    (e : m ↪ n) (A : Matrix k n ℝ) :
    A * (select e)ᵀ = A.submatrix id e := by
  ext i j
  simp [select, mul_apply]

lemma select_norm {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ↪ n) : ‖select e‖ ≤ 1 := by
  have hI : select e * (select e)ᵀ = 1 := by
    rw [select_mul]
    ext i j
    simp [select, Matrix.one_apply, e.injective.eq_iff, eq_comm]
  have h := l2_opNorm_conjTranspose_mul_self ((select e)ᵀ)
  rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, hI, norm_transpose] at h
  have hone := norm_one_le' (n := m)
  nlinarith [norm_nonneg (select e)]

lemma norm_sub {m n p q : Type} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]
    (A : Matrix m n ℝ) (e : p ↪ m) (f : q ↪ n) :
    ‖A.submatrix e f‖ ≤ ‖A‖ := by
  have heq : A.submatrix e f = select e * A * (select f)ᵀ := by
    rw [select_mul, mul_select_transpose]
    rfl
  rw [heq]
  calc
    ‖select e * A * (select f)ᵀ‖ ≤ ‖select e * A‖ * ‖(select f)ᵀ‖ :=
      Matrix.l2_opNorm_mul _ _
    _ ≤ ‖select e‖ * ‖A‖ * ‖select f‖ := by
      rw [norm_transpose]
      exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ ‖A‖ := by
      have h₁ := select_norm e
      have h₂ := select_norm f
      calc
        ‖select e‖ * ‖A‖ * ‖select f‖ ≤ (1 * ‖A‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)) h₂ (norm_nonneg _)
            (by positivity)
        _ = ‖A‖ := by ring

lemma norm_square_eq {m : Type} [Fintype m] (x : m → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]

end OMA.Mo387302

namespace OMA.Mo387302

def vcat {l m n : Type} (A : Matrix l n ℝ) (B : Matrix m n ℝ) : Matrix (l ⊕ m) n ℝ :=
  Matrix.of fun i j => Sum.elim (fun i => A i j) (fun i => B i j) i

lemma vcat_gram {l m n p : Type} [Fintype l] [Fintype m]
    (A : Matrix l n ℝ) (B : Matrix m n ℝ) (C : Matrix l p ℝ) (D : Matrix m p ℝ) :
    (vcat A B)ᵀ * vcat C D = Aᵀ * C + Bᵀ * D := by
  ext i j
  simp [Matrix.mul_apply, vcat, Fintype.sum_sum_type]

lemma vcat_mul {l m n p : Type} [Fintype n]
    (A : Matrix l n ℝ) (B : Matrix m n ℝ) (C : Matrix n p ℝ) :
    vcat A B * C = vcat (A * C) (B * C) := by
  ext i j
  cases i <;> simp [vcat, Matrix.mul_apply]

lemma blocks_mul_vcat {l m n p q : Type} [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix l n ℝ) (C : Matrix p m ℝ) (D : Matrix p n ℝ)
    (E : Matrix m q ℝ) (F : Matrix n q ℝ) :
    Matrix.fromBlocks A B C D * vcat E F = vcat (A * E + B * F) (C * E + D * F) := by
  ext i j
  cases i <;> simp [vcat, Matrix.mul_apply, Fintype.sum_sum_type]

lemma norm_gram {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ‖Aᵀ * A‖ = ‖A‖ ^ 2 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose_mul_self, pow_two]

lemma norm_vcat {l m n : Type} [Fintype l] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix l n ℝ) (B : Matrix m n ℝ) : ‖vcat A B‖ ≤ ‖A‖ + ‖B‖ := by
  have h : ‖vcat A B‖ ^ 2 ≤ ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
    rw [← norm_gram, vcat_gram, ← norm_gram A, ← norm_gram B]
    exact norm_add_le _ _
  have h₂ : ‖vcat A B‖ ^ 2 ≤ (‖A‖ + ‖B‖) ^ 2 := by
    nlinarith only [h, mul_nonneg (norm_nonneg A) (norm_nonneg B)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h₂

lemma norm_blocks {l m n p : Type} [Fintype l] [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq l] [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (A : Matrix l n ℝ) (B : Matrix l p ℝ) (C : Matrix m n ℝ) (D : Matrix m p ℝ) :
    ‖Matrix.fromBlocks A B C D‖ ≤ ‖A‖ + ‖B‖ + (‖C‖ + ‖D‖) := by
  have h : Matrix.fromBlocks A B C D = vcat (vcat Aᵀ Bᵀ)ᵀ (vcat Cᵀ Dᵀ)ᵀ := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [h]
  apply (norm_vcat _ _).trans
  rw [norm_transpose, norm_transpose]
  apply add_le_add
  · simpa only [norm_transpose] using norm_vcat Aᵀ Bᵀ
  · simpa only [norm_transpose] using norm_vcat Cᵀ Dᵀ

lemma norm_diff_isUnit {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : ‖A‖ < 1) : IsUnit ((1 : Matrix n n ℝ) + A) := by
  rw [← sub_neg_eq_add]
  exact isUnit_one_sub_of_norm_lt_one (by simpa only [norm_neg] using hA)

end OMA.Mo387302


open scoped Matrix BigOperators
open Matrix
namespace OMA.Mo387302

abbrev Lower {ι : Type} [LT ι] (M : Matrix ι ι ℝ) :=
  ∀ (i j : ι), i < j → M i j = 0

abbrev StrictLower {ι : Type} [LE ι] (M : Matrix ι ι ℝ) :=
  ∀ (i j : ι), i ≤ j → M i j = 0

abbrev Upper {ι : Type} [LT ι] (M : Matrix ι ι ℝ) :=
  ∀ (i j : ι), j < i → M i j = 0

lemma lower_mul {ι : Type} [Fintype ι] [LinearOrder ι]
    {A B : Matrix ι ι ℝ} (hA : Lower A) (hB : Lower B) : Lower (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : i < k
  · rw [hA _ _ hik, zero_mul]
  · rw [hB _ _ (lt_of_le_of_lt (not_lt.mp hik) hij), mul_zero]

lemma lower_mul_strict {ι : Type} [Fintype ι] [LinearOrder ι]
    {A B : Matrix ι ι ℝ} (hA : Lower A) (hB : StrictLower B) : StrictLower (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : i < k
  · rw [hA _ _ hik, zero_mul]
  · rw [hB _ _ ((not_lt.mp hik).trans hij), mul_zero]

lemma strict_mul_lower {ι : Type} [Fintype ι] [LinearOrder ι]
    {A B : Matrix ι ι ℝ} (hA : StrictLower A) (hB : Lower B) : StrictLower (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : i ≤ k
  · rw [hA _ _ hik, zero_mul]
  · rw [hB _ _ (lt_of_lt_of_le (not_le.mp hik) hij), mul_zero]

lemma upper_mul {ι : Type} [Fintype ι] [LinearOrder ι]
    {A B : Matrix ι ι ℝ} (hA : Upper A) (hB : Upper B) : Upper (A * B) := by
  have hh : Lower (Bᵀ * Aᵀ) := lower_mul (fun i j h => hB j i h) (fun i j h => hA j i h)
  rw [← transpose_mul] at hh
  exact fun i j h => hh j i h

lemma lower_inv {ι : Type} [Fintype ι] [LinearOrder ι]
    {A : Matrix ι ι ℝ} (hA : Lower A) : Lower A⁻¹ := by
  intro i j hij
  rw [Matrix.inv_def, Matrix.smul_apply, adjugate_apply]
  have hlow : Lower (A.updateRow j (Pi.single i 1)) := by
    intro x y hxy
    rw [updateRow_apply]
    split_ifs with hx
    · subst x
      simp [Pi.single_apply, (hij.trans hxy).ne']
    · exact hA _ _ hxy
  have hz : (A.updateRow j (Pi.single i 1)).det = 0 := by
    rw [det_of_lowerTriangular _ (show (A.updateRow j (Pi.single i 1)).IsLowerTriangular from
      fun {x y} h => hlow x y h)]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [updateRow_apply, Pi.single_apply, hij.ne']
  rw [hz, smul_zero]

lemma upper_inv {ι : Type} [Fintype ι] [LinearOrder ι]
    {A : Matrix ι ι ℝ} (hA : Upper A) : Upper A⁻¹ := by
  have h := lower_inv (A := Aᵀ) (fun i j h => hA j i h)
  rw [← transpose_nonsing_inv] at h
  exact fun i j hij => h j i hij

abbrev Prefix {n : ℕ} (i : Fin n) := {j : Fin n // j < i}

noncomputable def prefixMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Matrix (Prefix i) (Prefix i) ℝ :=
  M.submatrix Subtype.val Subtype.val

lemma exists_triangular {n : ℕ} (M E : Matrix (Fin n) (Fin n) ℝ) (hM : IsUnit M)
    (hpre : ∀ i : Fin n, IsUnit (prefixMat M i)) :
    ∃ L U : Matrix (Fin n) (Fin n) ℝ, StrictLower L ∧ Upper U ∧ L * M + M * U = E := by
  classical
  let v (i : Fin n) : Prefix i → ℝ := fun j => M i j.val
  let r (i : Fin n) : Prefix i → ℝ := v i ᵥ* (prefixMat M i)⁻¹
  let R : Matrix (Fin n) (Fin n) ℝ := fun i j => if h : j < i then r i ⟨j,h⟩ else 0
  let K : Matrix (Fin n) (Fin n) ℝ := 1 - R
  let B := K * M
  have hK : Lower K := by
    intro i j hij
    rw [show K = 1 - R from rfl, Matrix.sub_apply]
    simp [R, Matrix.one_apply, hij.ne, not_lt.mpr hij.le]
  have hKu : IsUnit K := by
    apply (Matrix.isUnit_iff_isUnit_det K).mpr
    rw [det_of_lowerTriangular K (show K.IsLowerTriangular from fun {i j} h => hK i j h)]
    have hd (i : Fin n) : K i i = 1 := by
      rw [show K = 1 - R from rfl, Matrix.sub_apply]
      simp [R]
    simp [hd]
  have hdetK : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hKu
  have hBu : IsUnit B := hKu.mul hM
  have hdetB : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hBu
  have hB : Upper B := by
    intro i j hj
    change ((1 - R) * M) i j = 0
    rw [sub_mul, one_mul, Matrix.sub_apply, sub_eq_zero]
    have hp := (Matrix.isUnit_iff_isUnit_det (prefixMat M i)).mp (hpre i)
    have hr : r i ᵥ* prefixMat M i = v i := by
      change (v i ᵥ* (prefixMat M i)⁻¹) ᵥ* prefixMat M i = v i
      rw [vecMul_vecMul, Matrix.nonsing_inv_mul _ hp, vecMul_one]
    have hj' := congrFun hr (⟨j,hj⟩ : Prefix i)
    change (∑ k : Prefix i, r i k * M k.val j) = M i j at hj'
    rw [← hj', mul_apply]
    calc
      (∑ k : Prefix i, r i k * M k.val j) =
          ∑ k ∈ Finset.univ.filter (fun k => k < i), R i k * M k j := by
        rw [Finset.sum_subtype (p := fun k : Fin n => k < i)
          (Finset.univ.filter (fun k => k < i)) (fun k => by simp) (fun k => R i k * M k j)]
        apply Finset.sum_congr rfl
        intro k _
        simp [R, k.property]
      _ = ∑ k, R i k * M k j := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k < i <;> simp [R, hk]
  let T := K * E * B⁻¹
  let X : Matrix (Fin n) (Fin n) ℝ := fun i j => if j < i then T i j else 0
  let Y := T - X
  have hX : StrictLower X := fun i j h => if_neg (not_lt.mpr h)
  have hY : Upper Y := by
    intro i j h
    rw [show Y = T - X from rfl, Matrix.sub_apply]
    simp [X, h]
  let L := K⁻¹ * X * K
  let U := B⁻¹ * Y * B
  refine ⟨L, U, strict_mul_lower (lower_mul_strict (lower_inv hK) hX) hK,
    upper_mul (upper_mul (upper_inv hB) hY) hB, ?_⟩
  have hKM : K⁻¹ * B = M := by
    rw [show B = K * M from rfl, Matrix.nonsing_inv_mul_cancel_left _ _ hdetK]
  have hMB : M * B⁻¹ = K⁻¹ := by
    calc
      M * B⁻¹ = (K⁻¹ * B) * B⁻¹ := by rw [hKM]
      _ = K⁻¹ := Matrix.mul_nonsing_inv_cancel_right _ _ hdetB
  have hXY : X + Y = T := by dsimp [Y]; abel
  calc
    L * M + M * U = K⁻¹ * X * B + K⁻¹ * Y * B := by
      dsimp [L,U]
      calc
        K⁻¹ * X * K * M + M * (B⁻¹ * Y * B) =
            K⁻¹ * X * (K * M) + (M * B⁻¹) * Y * B := by noncomm_ring
        _ = K⁻¹ * X * B + K⁻¹ * Y * B := by rw [hMB]
    _ = K⁻¹ * (X + Y) * B := by rw [mul_add, add_mul]
    _ = E := by
      rw [hXY]
      change K⁻¹ * (K * E * B⁻¹) * B = E
      calc
        K⁻¹ * (K * E * B⁻¹) * B = (K⁻¹ * K) * E * (B⁻¹ * B) := by noncomm_ring
        _ = E := by rw [Matrix.nonsing_inv_mul _ hdetK, Matrix.nonsing_inv_mul _ hdetB,
          one_mul, mul_one]

end OMA.Mo387302


open scoped BigOperators

namespace OMA.Mo387302

open Polynomial

noncomputable def cauchy {n : ℕ} (a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => a / (a + (j.val : ℝ) - (i.val : ℝ))

noncomputable def growth (a : ℝ) (n : ℕ) : ℝ :=
  ∏ j : Fin n, (1 + a / ((n : ℝ) - j.val))

lemma cauchy_last {n : ℕ} {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (y : Fin (n + 1) → ℝ)
    (hy : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), cauchy a i j * y j = 1) :
    y (Fin.last n) = growth a n := by
  classical
  let s : Finset (Fin (n + 1)) := Finset.univ
  let x (i : Fin (n + 1)) : ℝ := i.val
  let t (j : Fin (n + 1)) : ℝ := a + x j
  let P : ℝ[X] := ∏ j ∈ s, (X - C (t j))
  let Q : ℝ[X] := ∏ j ∈ s, (X - C (x j))
  let T (i : Fin (n + 1)) : ℝ[X] := ∏ j ∈ s.erase i, (X - C (t j))
  have hx : Function.Injective x := by
    intro i j h
    apply Fin.ext
    change (i.val : ℝ) = (j.val : ℝ) at h
    exact_mod_cast h
  have ht : Function.Injective t := fun _ _ h => hx (add_left_cancel h)
  have hxt (i j : Fin (n + 1)) : x i - t j ≠ 0 := by
    intro h
    dsimp [x, t] at h
    by_cases hij : i.val ≤ j.val
    · have hle : (i.val : ℝ) ≤ j.val := by exact_mod_cast hij
      linarith
    · have hlt : j.val + 1 ≤ i.val := by omega
      have hle : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hlt
      linarith
  have hfactor (j : Fin (n + 1)) : T j * (X - C (t j)) = P :=
    Finset.prod_erase_mul s (fun j => X - C (t j)) (Finset.mem_univ j)
  have hPmon : P.Monic := monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)
  have hQmon : Q.Monic := monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)
  have hdeg (f : Fin (n + 1) → ℝ) (u : Finset (Fin (n + 1))) :
      (∏ j ∈ u, (X - C (f j))).natDegree = u.card := by
    rw [natDegree_prod u _ (fun j _ => (monic_X_sub_C (f j)).ne_zero)]
    simp [natDegree_X_sub_C]
  have hPdeg : P.natDegree = n + 1 := by simp [P, s, hdeg]
  have hQdeg : Q.natDegree = n + 1 := by simp [Q, s, hdeg]
  have hTdeg (j : Fin (n + 1)) : (T j).natDegree = n := by
    simp [T, s, hdeg, Finset.card_erase_of_mem]
  let R : ℝ[X] := P - Q + ∑ j, C (a * y j) * T j
  have hRdeg : R.natDegree < n + 1 := by
    have hPQ : (P - Q).natDegree < n + 1 := by
      by_cases h0 : P - Q = 0
      · simp [h0]
      apply (natDegree_lt_iff_degree_lt h0).mpr
      have hp : P.degree = (n + 1 : ℕ) := by rw [degree_eq_natDegree hPmon.ne_zero, hPdeg]
      have hq : Q.degree = (n + 1 : ℕ) := by rw [degree_eq_natDegree hQmon.ne_zero, hQdeg]
      simpa only [hp] using degree_sub_lt (hp.trans hq.symm) hPmon.ne_zero
        (hPmon.leadingCoeff.trans hQmon.leadingCoeff.symm)
    refine (natDegree_add_le _ _).trans_lt (max_lt hPQ ?_)
    apply (natDegree_sum_le_of_forall_le _ _ ?_).trans_lt (Nat.lt_succ_self _)
    intro j _
    exact (natDegree_C_mul_le _ _).trans (hTdeg j).le
  have hRzero : R = 0 := by
    refine R.eq_zero_of_natDegree_lt_card_of_eval_eq_zero hx ?_ (by simpa using hRdeg)
    intro i
    have hQi : Q.eval (x i) = 0 := by
      simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    have hTi (j : Fin (n+1)) : (T j).eval (x i) = P.eval (x i) / (x i - t j) := by
      apply (eq_div_iff (hxt i j)).mpr
      simpa using congrArg (eval (x i)) (hfactor j)
    have hsum (j : Fin (n+1)) :
        a * y j * (P.eval (x i) / (x i - t j))
          = -(P.eval (x i) * (cauchy a i j * y j)) := by
      change a * y j * (P.eval (x i) / (x i - t j))
        = -(P.eval (x i) * (a / (t j - x i) * y j))
      rw [← neg_sub (x i) (t j), div_neg]
      ring
    simp only [R, eval_add, eval_sub, eval_finsetSum, eval_mul, eval_C, hQi, sub_zero, hTi, hsum,
      Finset.sum_neg_distrib, ← Finset.mul_sum, hy i, mul_one, add_neg_cancel]
  let l : Fin (n + 1) := Fin.last n
  have hPzero : P.eval (t l) = 0 := by
    simp only [P, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (sub_self _)
  have hTzero (j : Fin (n+1)) (hj : j ≠ l) : (T j).eval (t l) = 0 := by
    simp only [T, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ l⟩) (sub_self _)
  have heq := congrArg (eval (t l)) hRzero
  simp only [R, eval_add, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_zero, hPzero, zero_sub] at heq
  rw [Finset.sum_eq_single l] at heq
  · have heq' : Q.eval (t l) = a * y l * (T l).eval (t l) := by linarith
    have hQeval :
        Q.eval (t l) = (∏ j : Fin n, (a + (n : ℝ) - j.val)) * a := by
      simp [Q, s, eval_prod, Fin.prod_univ_castSucc, x, t, l]
    have hTeval : (T l).eval (t l) = ∏ j : Fin n, ((n : ℝ) - j.val) := by
      have hm : (Finset.univ : Finset (Fin (n+1))).erase l =
          Finset.univ.map (Fin.castSuccEmb (n := n)) := by
        ext j
        simp [l, Fin.exists_castSucc_eq]
      rw [show T l = ∏ j ∈ (Finset.univ : Finset (Fin (n+1))).erase l, (X - C (t j)) from rfl, hm]
      simp only [eval_prod, eval_sub, eval_X, eval_C, Finset.prod_map]
      apply Finset.prod_congr rfl
      intro j _
      simp [t, x, l, Fin.castSuccEmb]
    rw [hQeval, hTeval] at heq'
    have hn (j : Fin n) : (n : ℝ) - j.val ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast j.isLt))
    have hp : (∏ j : Fin n, ((n : ℝ) - j.val)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hn j)
    change y l = growth a n
    have heq'' : y l * (∏ j : Fin n, ((n : ℝ) - j.val)) =
        ∏ j : Fin n, (a + (n : ℝ) - j.val) := by
      apply mul_left_cancel₀ (ne_of_gt ha)
      linear_combination -heq'
    calc
      y l = (∏ j : Fin n, (a + (n : ℝ) - j.val)) / (∏ j : Fin n, ((n : ℝ) - j.val)) :=
        (eq_div_iff hp).mpr heq''
      _ = growth a n := by
        rw [growth, ← Finset.prod_div_distrib]
        apply Finset.prod_congr rfl
        intro j _
        field_simp [hn j]
        ring
  · intro j _ hj
    rw [hTzero j hj, mul_zero]
  · simp

end OMA.Mo387302

namespace OMA.Mo387302

lemma growth_succ (a : ℝ) (n : ℕ) :
    growth a (n + 1) = growth a n * (1 + a / (n + 1)) := by
  rw [growth, Fin.prod_univ_succ, mul_comm]
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one, growth]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  congr 2
  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring

lemma growth_range (a : ℝ) (n : ℕ) :
    growth a n = ∏ j ∈ Finset.range n, (1 + a / ((j : ℝ) + 1)) := by
  induction n with
  | zero => simp [growth]
  | succ n ih => rw [growth_succ, Finset.prod_range_succ, ih]

lemma growth_one_le {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 1 ≤ growth a n := by
  rw [growth_range]
  apply Finset.one_le_prod
  intro j _
  have h : 0 ≤ a / ((j : ℝ) + 1) := by positivity
  linarith

lemma growth_mono {a : ℝ} (ha : 0 ≤ a) : Monotone (growth a) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [growth_succ]
  have hb : 0 ≤ a / ((n : ℝ) + 1) := by positivity
  have hg := growth_one_le ha n
  nlinarith only [mul_nonneg (show 0 ≤ growth a n by linarith) hb]

lemma bernoulli_real {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hm := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + x)
    nlinarith only [hm, mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (sq_nonneg x)]

lemma growth_pow_two {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    (1 + a / 2) ^ k ≤ growth a (2 ^ k) := by
  induction k with
  | zero => simpa using growth_one_le ha 1
  | succ k ih =>
    let m : ℕ := 2 ^ k
    have hm : 0 < m := by dsimp [m]; positivity
    have hmc : (0 : ℝ) < m := by exact_mod_cast hm
    have heq : 2 ^ (k + 1) = m + m := by rw [pow_succ]; omega
    rw [heq, growth_range, Finset.prod_range_add, ← growth_range, pow_succ]
    have hb : 1 + a / 2 ≤ ∏ j ∈ Finset.range m, (1 + a / (((m + j : ℕ) : ℝ) + 1)) := by
      have hh : (m : ℝ) * (a / (2 * m)) = a / 2 := by field_simp
      calc
        1 + a / 2 ≤ (1 + a / (2 * m)) ^ m := by
          rw [← hh]
          exact bernoulli_real (by positivity) m
        _ = ∏ _j ∈ Finset.range m, (1 + a / (2 * m)) := by simp
        _ ≤ _ := by
          apply Finset.prod_le_prod (fun _ _ => by positivity)
          intro j hj
          have hnj : m + j + 1 ≤ 2 * m := by
            have := Finset.mem_range.mp hj
            omega
          have hle : ((m + j : ℕ) : ℝ) + 1 ≤ 2 * m := by exact_mod_cast hnj
          gcongr
    have hg := growth_one_le ha m
    exact mul_le_mul ih hb (by positivity) (by linarith)

end OMA.Mo387302


open scoped Matrix Matrix.Norms.L2Operator BigOperators Interval Real
open Matrix MeasureTheory

namespace OMA.Mo387302

noncomputable def phase (a u : ℝ) : ℂ := Complex.exp ((↑(Real.pi * a * u) : ℂ) * Complex.I)

noncomputable def sinc (a : ℝ) : ℝ :=
  if a = 0 then 1 else Real.sin (Real.pi * a) / (Real.pi * a)

lemma continuous_phase (a : ℝ) : Continuous (phase a) := by
  unfold phase
  fun_prop

lemma phase_add (a b u : ℝ) : phase (a + b) u = phase a u * phase b u := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma phase_neg (a u : ℝ) : phase (-a) u = (starRingEnd ℂ) (phase a u) := by
  rw [phase, phase, ← Complex.exp_conj]
  push_cast
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

lemma integral_phase (a : ℝ) :
    (∫ u in (-1 : ℝ)..1, phase a u) = ((2 * sinc a : ℝ) : ℂ) := by
  by_cases ha : a = 0
  · simp [ha, phase, sinc]
    norm_num
  have hden : (Real.pi * a : ℝ) ≠ 0 := mul_ne_zero Real.pi_ne_zero ha
  let w : ℂ := (↑(Real.pi * a) : ℂ) * Complex.I
  have hw : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hden) Complex.I_ne_zero
  have hf (u : ℝ) : phase a u = Complex.exp ((u : ℂ) * w) := by
    rw [phase]
    congr 1
    push_cast
    dsimp [w]
    push_cast
    ring
  have hi : (∫ u in (-1 : ℝ)..1, phase a u) =
      phase a 1 / w - phase a (-1) / w := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => phase a u / w)
    · intro u _
      have hd := ((hasDerivAt_id u).ofReal_comp.mul_const w).cexp.div_const w
      simpa only [hf, id_eq, Complex.ofReal_one, one_mul, mul_div_cancel_right₀ _ hw] using hd
    · exact (continuous_phase a).intervalIntegrable _ _
  let z : ℂ := (↑(Real.pi * a) : ℂ)
  have hp : phase a 1 = Complex.cos z + Complex.sin z * Complex.I := by
    rw [phase, mul_one, Complex.exp_mul_I]
  have hm : phase a (-1) = Complex.cos z - Complex.sin z * Complex.I := by
    rw [phase, mul_neg, mul_one, Complex.ofReal_neg, Complex.exp_mul_I]
    simp [z, sub_eq_add_neg]
  have hR : ((2 * (Real.sin (Real.pi * a) / (Real.pi * a)) : ℝ) : ℂ) =
      2 * (Complex.sin z / z) := by
    simp only [z, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sin, Complex.ofReal_ofNat]
  rw [hi, hp, hm, sinc, if_neg ha, hR]
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr hden
  change (Complex.cos z + Complex.sin z * Complex.I) / (z * Complex.I) -
      (Complex.cos z - Complex.sin z * Complex.I) / (z * Complex.I) = _
  field_simp
  ring

noncomputable def wave {n : ℕ} (x : Fin n → ℝ) (u : ℝ) : ℂ :=
  ∑ j : Fin n, (↑(x j) : ℂ) * phase j.val u

lemma continuous_wave {n : ℕ} (x : Fin n → ℝ) : Continuous (wave x) := by
  unfold wave
  exact continuous_finset_sum _ (fun j _ => continuous_const.mul (continuous_phase _))

noncomputable def kernel {n : ℕ} (a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => sinc (a + (j.val : ℝ) - (i.val : ℝ))

lemma kernel_zero (n : ℕ) : (kernel (n := n) 0) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [kernel, sinc]
  · have h' : (j.val : ℝ) - i.val ≠ 0 := by
      intro hz
      apply h
      apply Fin.ext
      exact_mod_cast (sub_eq_zero.mp hz).symm
    have hs : Real.sin (Real.pi * ((j.val : ℝ) - i.val)) = 0 := by
      rw [mul_comm]
      have hh : ((j.val : ℝ) - i.val) = ((j.val : ℤ) - i.val : ℤ) := by push_cast; ring
      rw [hh, Real.sin_int_mul_pi]
    simp [kernel, Matrix.one_apply, sinc, h, h', hs]

lemma integral_kernel {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) :
    (∫ u in (-1 : ℝ)..1, phase a u * wave x u * (starRingEnd ℂ) (wave y u))
      = ((2 * (y ⬝ᵥ (kernel a *ᵥ x)) : ℝ) : ℂ) := by
  classical
  have hfun (u : ℝ) :
      phase a u * wave x u * (starRingEnd ℂ) (wave y u) =
        ∑ i : Fin n, ∑ j : Fin n, ((↑(y i * x j) : ℂ) *
          phase (a + (j.val : ℝ) - (i.val : ℝ)) u) := by
    simp only [wave, map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [sub_eq_add_neg, phase_add, phase_add, phase_neg]
    push_cast
    ring
  simp_rw [hfun]
  rw [intervalIntegral.integral_finsetSum]
  · trans ∑ i : Fin n, ∑ j : Fin n, (↑(y i * x j) : ℂ) *
        ↑(2 * sinc (a + (j.val : ℝ) - (i.val : ℝ)))
    · apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul, integral_phase]
      · intro j _
        exact (continuous_const.mul (continuous_phase _)).intervalIntegrable _ _
    · simp only [dotProduct, mulVec, kernel, of_apply, Finset.mul_sum, Complex.ofReal_sum,
        Complex.ofReal_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
  · intro i _
    exact (continuous_finset_sum _ (fun j _ => continuous_const.mul (continuous_phase _))).intervalIntegrable _ _

lemma integral_wave_sq {n : ℕ} (x : Fin n → ℝ) :
    (∫ u in (-1 : ℝ)..1, ‖wave x u‖ ^ 2) =
      2 * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
  have hc : IntervalIntegrable (fun u => wave x u * (starRingEnd ℂ) (wave x u))
      volume (-1) 1 := ((continuous_wave x).mul (Complex.continuous_conj.comp (continuous_wave x))).intervalIntegrable _ _
  have h := congrArg Complex.re (integral_kernel 0 x x)
  simp only [phase, zero_mul, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul,
    kernel_zero, one_mulVec, Complex.ofReal_re] at h
  have h' := Complex.reCLM.intervalIntegral_comp_comm hc
  simp only [Complex.reCLM_apply] at h'
  rw [h] at h'
  have hpoint (u : ℝ) : (wave x u * (starRingEnd ℂ) (wave x u)).re = ‖wave x u‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hpoint] at h'
  rw [h', EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [dotProduct, pow_two]

lemma integral_kernel_sub {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) :
    (∫ u in (-1 : ℝ)..1, (phase a u - 1) * wave x u * (starRingEnd ℂ) (wave y u)) =
      ((2 * (y ⬝ᵥ ((kernel a - 1) *ᵥ x)) : ℝ) : ℂ) := by
  have hi (b : ℝ) : IntervalIntegrable
      (fun u => phase b u * wave x u * (starRingEnd ℂ) (wave y u)) volume (-1) 1 :=
    (((continuous_phase b).mul (continuous_wave x)).mul
      (Complex.continuous_conj.comp (continuous_wave y))).intervalIntegrable _ _
  simp only [sub_mul, one_mul]
  have hz (u : ℝ) : phase 0 u = 1 := by simp [phase]
  have hi0 := hi 0
  simp only [hz, one_mul] at hi0
  rw [intervalIntegral.integral_sub (hi a) hi0, integral_kernel]
  have hh := integral_kernel 0 x y
  simp only [hz, one_mul, kernel_zero] at hh
  rw [hh, sub_mulVec, dotProduct_sub]
  push_cast
  ring

end OMA.Mo387302


open scoped Matrix Matrix.Norms.L2Operator BigOperators Interval Real
open Matrix MeasureTheory

namespace OMA.Mo387302

noncomputable abbrev el2 {m : Type} [Fintype m] (x : m → ℝ) :=
  ‖(WithLp.toLp 2 x : EuclideanSpace ℝ m)‖

lemma self_dot {m : Type} [Fintype m] (x : m → ℝ) : x ⬝ᵥ x = el2 x ^ 2 := by
  rw [norm_square_eq]
  simp only [dotProduct, pow_two]

lemma el2_smul {m : Type} [Fintype m] (r : ℝ) (x : m → ℝ) :
    el2 (r • x) = |r| * el2 x := by
  change ‖r • (WithLp.toLp 2 x : EuclideanSpace ℝ m)‖ = _
  rw [norm_smul, Real.norm_eq_abs]

lemma norm_of_balanced {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ (x : n → ℝ) (y : m → ℝ), el2 x = el2 y →
      |y ⬝ᵥ (A *ᵥ x)| ≤ b * el2 x ^ 2) : ‖A‖ ≤ b := by
  apply norm_bound_action A b hb
  intro x
  let z := A *ᵥ x
  change el2 z ≤ b * el2 x
  by_cases hx : el2 x = 0
  · have h0 : x = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp hx)
    have hz0 : z = 0 := by
      change A *ᵥ x = 0
      rw [h0, Matrix.mulVec_zero]
    rw [hz0, h0]
    change ‖(0 : EuclideanSpace ℝ m)‖ ≤ b * ‖(0 : EuclideanSpace ℝ n)‖
    simp
  by_cases hz : el2 z = 0
  · rw [hz]
    positivity
  have hx' : 0 < el2 x := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
  have hz' : 0 < el2 z := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  let c := el2 x / el2 z
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc' : c * el2 z = el2 x := div_mul_cancel₀ _ hz
  have he : el2 x = el2 (c • z) := by rw [el2_smul, abs_of_nonneg hc, hc']
  have hmain := h x (c • z) he
  change |(c • z) ⬝ᵥ z| ≤ b * el2 x ^ 2 at hmain
  rw [smul_dotProduct, smul_eq_mul, self_dot, abs_of_nonneg (by positivity)] at hmain
  rw [pow_two, ← mul_assoc, hc'] at hmain
  exact le_of_mul_le_mul_left (by simpa only [pow_two, mul_left_comm b] using hmain) hx'

lemma kernel_norm_bound {a : ℝ} (ha : 0 ≤ a) (ha' : Real.pi * a ≤ 1) (n : ℕ) :
    ‖(kernel (n := n) a) - 1‖ ≤ 2 * (Real.pi * a) := by
  let b := 2 * (Real.pi * a)
  have hbn : 0 ≤ b := by dsimp [b]; positivity
  apply norm_of_balanced _ hbn
  intro x y hx
  let f (u : ℝ) := (phase a u - 1) * wave x u * (starRingEnd ℂ) (wave y u)
  have hc : Continuous f :=
    (((continuous_phase a).sub continuous_const).mul (continuous_wave x)).mul
      (Complex.continuous_conj.comp (continuous_wave y))
  have hphase (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) : ‖phase a u - 1‖ ≤ b := by
    have hπ : 0 ≤ Real.pi * a := by positivity
    have hp : ‖((↑(Real.pi * a * u) : ℂ) * Complex.I)‖ ≤ Real.pi * a := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hπ]
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left (abs_le.mpr hu) hπ)
    exact (Complex.norm_exp_sub_one_le (hp.trans ha')).trans
      (mul_le_mul_of_nonneg_left hp (by norm_num))
  have hpoint (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
      ‖f u‖ ≤ (b / 2) * (‖wave x u‖ ^ 2 + ‖wave y u‖ ^ 2) := by
    dsimp [f]
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have hh₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hphase u hu) (norm_nonneg (wave x u)))
      (norm_nonneg (wave y u))
    have hh₂ := mul_nonneg hbn (sq_nonneg (‖wave x u‖ - ‖wave y u‖))
    nlinarith only [hh₁, hh₂]
  have hcx : Continuous (fun u => ‖wave x u‖ ^ 2) := (continuous_wave x).norm.pow 2
  have hcy : Continuous (fun u => ‖wave y u‖ ^ 2) := (continuous_wave y).norm.pow 2
  have hle : ‖∫ u in (-1 : ℝ)..1, f u‖ ≤ 2 * (b * el2 x ^ 2) := by
    calc
      _ ≤ ∫ u in (-1 : ℝ)..1, ‖f u‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ u in (-1 : ℝ)..1, (b / 2) * (‖wave x u‖ ^ 2 + ‖wave y u‖ ^ 2) :=
        intervalIntegral.integral_mono_on (by norm_num)
          (hc.norm.intervalIntegrable _ _)
          ((continuous_const.mul (hcx.add hcy)).intervalIntegrable _ _) hpoint
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hcx.intervalIntegrable _ _) (hcy.intervalIntegrable _ _),
          integral_wave_sq, integral_wave_sq]
        change b / 2 * (2 * el2 x ^ 2 + 2 * el2 y ^ 2) = _
        rw [← hx]
        ring
  rw [show (∫ u in (-1 : ℝ)..1, f u) =
      ((2 * (y ⬝ᵥ ((kernel a - 1) *ᵥ x)) : ℝ) : ℂ) from integral_kernel_sub a x y,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hle
  linarith

noncomputable def alpha : ℝ := (1024 * Real.pi)⁻¹
noncomputable def amplitude : ℝ := Real.sin (Real.pi * alpha) / (Real.pi * alpha)

lemma alpha_pos : 0 < alpha := by unfold alpha; positivity

lemma angle_alpha : Real.pi * alpha = 1 / 1024 := by
  unfold alpha
  field_simp

lemma alpha_lt_one : alpha < 1 := by
  have hpi := Real.pi_gt_three
  have h := angle_alpha
  nlinarith [mul_nonneg (show 0 ≤ Real.pi - 3 by linarith) alpha_pos.le]

lemma amplitude_pos : 0 < amplitude := by
  rw [amplitude, angle_alpha]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])) (by norm_num)

lemma amplitude_le_one : amplitude ≤ 1 := by
  rw [amplitude, angle_alpha]
  exact (div_le_one (by norm_num)).mpr (Real.sin_le (by norm_num))

lemma sin_sub_nat_pi (x : ℝ) (n : ℕ) :
    Real.sin (x - (n : ℝ) * Real.pi) = (-1 : ℝ) ^ n * Real.sin x := by
  rw [show x - (n : ℝ) * Real.pi = -(-x + (n : ℝ) * Real.pi) by ring,
      Real.sin_neg, Real.sin_add_nat_mul_pi, Real.sin_neg, mul_neg, neg_neg]

def signs (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => (-1 : ℝ) ^ i.val)

lemma signs_sq (n : ℕ) : signs n * signs n = 1 := by
  rw [signs, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    simp [← mul_pow]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply, h]

lemma signs_norm (n : ℕ) : ‖signs n‖ ≤ 1 := by
  have ht : (signs n)ᵀ = signs n := Matrix.diagonal_transpose _
  have h := norm_gram (signs n)
  rw [ht, signs_sq] at h
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    (by simpa [← h] using norm_one_le' (n := Fin n))

lemma cauchy_kernel (n : ℕ) :
    amplitude • (cauchy (n := n) alpha) = signs n * kernel alpha * signs n := by
  ext i j
  have hj : alpha + (j.val : ℝ) - (i.val : ℝ) ≠ 0 := by
    intro h
    by_cases hij : i.val ≤ j.val
    · have hle : (i.val : ℝ) ≤ j.val := by exact_mod_cast hij
      linarith [alpha_pos]
    · have hik : j.val + 1 ≤ i.val := by omega
      have hle : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hik
      linarith [alpha_lt_one]
  have hs : Real.sin (Real.pi * (alpha + (j.val : ℝ) - (i.val : ℝ))) =
      (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val * Real.sin (Real.pi * alpha) := by
    rw [show Real.pi * (alpha + (j.val : ℝ) - (i.val : ℝ)) =
        (Real.pi * alpha + (j.val : ℝ) * Real.pi) - (i.val : ℝ) * Real.pi by ring,
      sin_sub_nat_pi, Real.sin_add_nat_mul_pi]
    ring
  simp only [Matrix.smul_apply, smul_eq_mul, signs, Matrix.mul_diagonal, Matrix.diagonal_mul,
    kernel, Matrix.of_apply, sinc, if_neg hj, hs, cauchy, amplitude]
  have hh (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hsign : (-1 : ℝ) ^ i.val * ((-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val *
      Real.sin (Real.pi * alpha)) * (-1 : ℝ) ^ j.val = Real.sin (Real.pi * alpha) := by
    calc
      _ = ((-1 : ℝ) ^ i.val * (-1 : ℝ) ^ i.val) *
          ((-1 : ℝ) ^ j.val * (-1 : ℝ) ^ j.val) * Real.sin (Real.pi * alpha) := by ring
      _ = _ := by simp [hh]
  have hright :
      (-1 : ℝ) ^ i.val *
          (((-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val * Real.sin (Real.pi * alpha)) /
            (Real.pi * (alpha + (j.val : ℝ) - i.val))) * (-1 : ℝ) ^ j.val =
        Real.sin (Real.pi * alpha) / (Real.pi * (alpha + (j.val : ℝ) - i.val)) := by
    calc
      _ = ((-1 : ℝ) ^ i.val * ((-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val *
          Real.sin (Real.pi * alpha)) * (-1 : ℝ) ^ j.val) /
            (Real.pi * (alpha + (j.val : ℝ) - i.val)) := by ring
      _ = _ := by rw [hsign]
  rw [hright]
  field_simp [alpha_pos.ne', Real.pi_ne_zero, hj]

lemma scaled_cauchy_bound (n : ℕ) :
    ‖((65 / 64 : ℝ) * amplitude) • (cauchy (n := n) alpha) -
        (65 / 64 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 / 256 := by
  rw [← smul_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 65 / 64),
    cauchy_kernel]
  have h : signs n * kernel alpha * signs n - 1 = signs n * (kernel alpha - 1) * signs n := by
    rw [mul_sub, sub_mul, mul_one, signs_sq]
  rw [h]
  have hk := kernel_norm_bound alpha_pos.le (by rw [angle_alpha]; norm_num) n
  rw [angle_alpha] at hk
  have hh : ‖signs n * (kernel alpha - 1) * signs n‖ ≤ ‖(kernel (n := n) alpha) - 1‖ := by
    calc
      _ ≤ ‖signs n * (kernel alpha - 1)‖ * ‖signs n‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖(kernel (n := n) alpha) - 1‖ * 1 := by
        apply mul_le_mul _ (signs_norm n) (norm_nonneg _) (norm_nonneg _)
        exact (Matrix.l2_opNorm_mul _ _).trans (by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (signs_norm n) (norm_nonneg _))
      _ = _ := mul_one _
  linarith [hh.trans hk]

end OMA.Mo387302


open scoped Matrix Matrix.Norms.L2Operator BigOperators
open Matrix

namespace OMA.Mo387302

lemma schur_equation {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (D Di : Matrix m m ℝ) (Q : Matrix m n ℝ) (E : Matrix n n ℝ)
    (hD : D * Di = 1) (hDi : Di * D = 1)
    (L U : Matrix (m ⊕ n) (m ⊕ n) ℝ) (hL : L.toBlocks₁₂ = 0) (hU : U.toBlocks₂₁ = 0)
    (h : L * fromBlocks D Q (-Qᵀ) E + fromBlocks D Q (-Qᵀ) E * U = 1) :
    L.toBlocks₂₂ * (E + Qᵀ * Di * Q) + (E + Qᵀ * Di * Q) * U.toBlocks₂₂ =
      1 - Qᵀ * Di * Di * Q := by
  let S := E + Qᵀ * Di * Q
  let B : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks D 0 0 S
  let F : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks 1 0 (-(Qᵀ * Di)) 1
  let Fi : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks 1 0 (Qᵀ * Di) 1
  let G : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks 1 (Di * Q) 0 1
  let Gi : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks 1 (-(Di * Q)) 0 1
  have hFBG : F * B * G = fromBlocks D Q (-Qᵀ) E := by
    simp only [F, B, G, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      zero_add, add_zero, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.neg_mul, Matrix.mul_assoc Qᵀ Di D, hDi, Matrix.mul_one,
      ← Matrix.mul_assoc D Di Q, hD, Matrix.one_mul]
    congr 1
    dsimp [S]
    rw [Matrix.neg_mul, ← Matrix.mul_assoc Qᵀ Di Q]
    abel
  have hF : Fi * F = 1 := by
    simp [Fi, F, fromBlocks_multiply, fromBlocks_one]
  have hG : G * Gi = 1 := by
    simp [G, Gi, fromBlocks_multiply, fromBlocks_one]
  have hrew : (Fi * L * F) * B + B * (G * U * Gi) = Fi * Gi := by
    calc
      _ = (Fi * L * F) * B * (G * Gi) + (Fi * F) * B * (G * U * Gi) := by
        rw [hF, hG, mul_one, one_mul]
      _ = Fi * (L * (F * B * G) + (F * B * G) * U) * Gi := by noncomm_ring
      _ = _ := by rw [hFBG, h, mul_one]
  have hLL : fromBlocks L.toBlocks₁₁ 0 L.toBlocks₂₁ L.toBlocks₂₂ = L := by
    rw [← hL, fromBlocks_toBlocks]
  have hUU : fromBlocks U.toBlocks₁₁ U.toBlocks₁₂ 0 U.toBlocks₂₂ = U := by
    rw [← hU, fromBlocks_toBlocks]
  have h22 (X Y : Matrix (m ⊕ n) (m ⊕ n) ℝ) :
      (X + Y).toBlocks₂₂ = X.toBlocks₂₂ + Y.toBlocks₂₂ := rfl
  have hh := congrArg Matrix.toBlocks₂₂ hrew
  rw [h22, ← hLL, ← hUU] at hh
  simp only [F, Fi, G, Gi, B, fromBlocks_multiply, toBlocks_fromBlocks₂₂,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, zero_add, add_zero,
    Matrix.mul_neg, neg_zero] at hh
  change L.toBlocks₂₂ * S + S * U.toBlocks₂₂ = _
  rw [hh, ← Matrix.mul_assoc (Qᵀ * Di) Di Q, sub_eq_add_neg, add_comm]

end OMA.Mo387302


open scoped Matrix Matrix.Norms.L2Operator MatrixOrder BigOperators RealInnerProductSpace
open Matrix

namespace OMA.Mo387302

abbrev Pair (m : ℕ) := Fin m ⊕ Fin m
abbrev Head (m : ℕ) := Pair m ⊕ Pair m
abbrev Whole (m : ℕ) := Head m ⊕ Pair m

def leftEmb (m n : Type) : m ↪ m ⊕ n := ⟨Sum.inl, Sum.inl_injective⟩
def rightEmb (m n : Type) : n ↪ m ⊕ n := ⟨Sum.inr, Sum.inr_injective⟩

lemma close_nonnegative {n : Type} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (c : ℝ) (hs : Hᵀ = H) (hn : ‖H - c • 1‖ ≤ c) :
    H.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  intro x
  let T : Matrix n n ℝ := H - c • 1
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 x
  let z : EuclideanSpace ℝ n := WithLp.toLp 2 (T *ᵥ x)
  have hd : inner ℝ v z = x ⬝ᵥ (T *ᵥ x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hbound : |x ⬝ᵥ (T *ᵥ x)| ≤ c * el2 x ^ 2 := by
    rw [← hd]
    apply (abs_real_inner_le_norm v z).trans
    have hT : ‖z‖ ≤ c * ‖v‖ :=
      (norm_action T x).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    calc
      ‖v‖ * ‖z‖ ≤ ‖v‖ * (c * ‖v‖) := mul_le_mul_of_nonneg_left hT (norm_nonneg _)
      _ = _ := by change el2 x * (c * el2 x) = _; ring
  have ht : H = T + c • 1 := by dsimp [T]; abel
  rw [star_trivial, ht, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, self_dot]
  linarith only [(abs_le.mp hbound).1]

lemma sym_skew_split {n : Type} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : ‖S - (65 / 64 : ℝ) • 1‖ ≤ 1 / 256) :
    ∃ H K : Matrix n n ℝ, S = 1 + K + H ∧ Hᵀ = H ∧ Kᵀ = -K ∧
      ‖H - (1 / 64 : ℝ) • 1‖ ≤ 1 / 256 ∧ ‖K‖ ≤ 1 / 256 ∧
      (∀ i j, S i j = 0 → S j i = 0 → i ≠ j → H i j = 0) := by
  let H := (1 / 2 : ℝ) • (S + Sᵀ) - 1
  let K := (1 / 2 : ℝ) • (S - Sᵀ)
  let T := S - (65 / 64 : ℝ) • (1 : Matrix n n ℝ)
  have hT : Tᵀ = Sᵀ - (65 / 64 : ℝ) • (1 : Matrix n n ℝ) := by
    simp only [T, transpose_sub, transpose_smul, transpose_one]
  have hnorm : ‖Tᵀ‖ ≤ 1 / 256 := by rwa [norm_transpose]
  have h₁ : H - (1 / 64 : ℝ) • 1 = (1 / 2 : ℝ) • (T + Tᵀ) := by
    rw [hT]
    dsimp [H,T]
    module
  have h₂ : K = (1 / 2 : ℝ) • (T - Tᵀ) := by
    rw [hT]
    dsimp [K,T]
    module
  refine ⟨H,K,?_,?_,?_,?_,?_,?_⟩
  · dsimp [H,K]
    module
  · dsimp only [H]
    rw [transpose_sub, transpose_smul, transpose_add, transpose_transpose, transpose_one, add_comm]
  · dsimp only [K]
    rw [transpose_smul, transpose_sub, transpose_transpose, ← neg_sub S Sᵀ, smul_neg]
  · rw [h₁, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    linarith [norm_add_le T Tᵀ]
  · rw [h₂, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    linarith [norm_sub_le T Tᵀ]
  · intro i j hij hji hne
    change ((1 / 2 : ℝ) • (S + Sᵀ) - 1) i j = 0
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, hij, hji, hne]

def crossR (m : ℕ) : Matrix (Fin m) (Pair m) ℝ :=
  select (leftEmb (Fin m) (Fin m)) + select (rightEmb (Fin m) (Fin m))

lemma crossR_norm (m : ℕ) : ‖crossR m‖ ≤ 2 := by
  unfold crossR
  linarith [norm_add_le (select (leftEmb (Fin m) (Fin m))) (select (rightEmb (Fin m) (Fin m))),
    select_norm (leftEmb (Fin m) (Fin m)), select_norm (rightEmb (Fin m) (Fin m))]

lemma crossR_gram (m : ℕ) (i j : Fin m) :
    ((crossR m)ᵀ * crossR m) (Sum.inr i) (Sum.inl j) = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
  simp [crossR, Matrix.mul_apply, select, leftEmb, rightEmb, Matrix.one_apply, eq_comm]

lemma embed_schur (m : ℕ) (B : Matrix (Fin m) (Fin m) ℝ)
    (hB : ‖B - (65 / 64 : ℝ) • 1‖ ≤ 1 / 256) :
    ∃ A : Matrix (Whole m) (Whole m) ℝ, Aᵀ = -A ∧ ‖A‖ < 1 ∧
      ∀ L U : Matrix (Whole m) (Whole m) ℝ, L.toBlocks₁₂ = 0 → U.toBlocks₂₁ = 0 →
        L * (1 + A) + (1 + A) * U = 1 →
        ∀ i j : Fin m,
          (L.toBlocks₂₂ * fromBlocks B 0 0 ((65 / 64 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) +
            fromBlocks B 0 0 ((65 / 64 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) *
              U.toBlocks₂₂) (Sum.inr i) (Sum.inl j) =
              (1 / 33800 : ℝ) * (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
  classical
  let I₀ : Matrix (Fin m) (Fin m) ℝ := 1
  let S : Matrix (Pair m) (Pair m) ℝ := fromBlocks B 0 0 ((65 / 64 : ℝ) • I₀)
  have hS : ‖S - (65 / 64 : ℝ) • 1‖ ≤ 1 / 256 := by
    have he : S - (65 / 64 : ℝ) • 1 = fromBlocks (B - (65 / 64 : ℝ) • I₀) 0 0
        (0 : Matrix (Fin m) (Fin m) ℝ) := by
      ext i j
      cases i <;> cases j <;>
        simp [S, I₀, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
    rw [he]
    exact (norm_blocks _ _ _ _).trans (by simpa [I₀] using hB)
  obtain ⟨H,K,hSK,hH,hK,hHclose,hKsmall,hHz⟩ := sym_skew_split S hS
  let R := crossR m
  let P : Matrix (Pair m) (Pair m) ℝ := Rᵀ * R
  have hP : ‖P‖ ≤ 4 := by
    rw [show P = Rᵀ * R from rfl, norm_gram]
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) (crossR_norm m) 2) (by norm_num)
  let residualGram := H - (1 / 1040 : ℝ) • P
  have hX : residualGramᵀ = residualGram := by
    simp only [residualGram, transpose_sub, transpose_smul, hH, P, transpose_mul, transpose_transpose]
  have hXdiff : ‖residualGram - (1 / 64 : ℝ) • 1‖ ≤ 1 / 128 := by
    have he : residualGram - (1 / 64 : ℝ) • 1 =
        (H - (1 / 64 : ℝ) • 1) - (1 / 1040 : ℝ) • P := by dsimp [residualGram]; abel
    rw [he]
    apply (norm_sub_le _ _).trans
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/1040)]
    linarith only [hP, hHclose]
  have hXpos := close_nonnegative residualGram (1/64) hX (hXdiff.trans (by norm_num))
  obtain ⟨Q₀, hQ₀⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hXpos.nonneg
  have hQ₀' : Q₀ᵀ * Q₀ = residualGram := hQ₀.symm
  have hQ₀norm : ‖Q₀‖ ≤ 1 / 4 := by
    have hx : ‖residualGram‖ ≤ 3 / 128 := by
      have he : residualGram = (residualGram - (1 / 64 : ℝ) • 1) + (1 / 64 : ℝ) • 1 := by abel
      calc
        ‖residualGram‖ = ‖(residualGram - (1/64 : ℝ) • 1) + (1/64 : ℝ) • 1‖ := congrArg norm he
        _ ≤ _ := by
          have hh := norm_add_le (residualGram - (1 /64 : ℝ) • 1)
            ((1 / 64 : ℝ) • (1 : Matrix (Pair m) (Pair m) ℝ))
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/64)] at hh
          linarith only [hh, hXdiff, norm_one_le' (n := Pair m)]
    rw [← hQ₀', norm_gram] at hx
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/4)).mp (hx.trans (by norm_num))
  let Y : Matrix (Pair m) (Pair m) ℝ := vcat ((1 / 32 : ℝ) • R) 0
  let Q : Matrix (Head m) (Pair m) ℝ := vcat Q₀ Y
  let Z := fromBlocks I₀ ((1 / 8 : ℝ) • I₀) ((-1 / 8 : ℝ) • I₀) I₀
  let Zi := fromBlocks ((64 / 65 : ℝ) • I₀) ((-8 / 65 : ℝ) • I₀)
    ((8 / 65 : ℝ) • I₀) ((64 / 65 : ℝ) • I₀)
  let D := fromBlocks (1 : Matrix (Pair m) (Pair m) ℝ) 0 0 Z
  let Di := fromBlocks (1 : Matrix (Pair m) (Pair m) ℝ) 0 0 Zi
  have hZ : Z * Zi = 1 := by
    rw [← fromBlocks_one]
    simp only [Z, Zi, fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, smul_smul, I₀, Matrix.one_mul, Matrix.mul_one]
    congr 1 <;> module
  have hZi : Zi * Z = 1 := by
    rw [← fromBlocks_one]
    simp only [Z, Zi, fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, smul_smul, I₀, Matrix.one_mul, Matrix.mul_one]
    congr 1 <;> module
  have hD : D * Di = 1 := by simp [D, Di, fromBlocks_multiply, hZ, fromBlocks_one]
  have hDi : Di * D = 1 := by simp [D, Di, fromBlocks_multiply, hZi, fromBlocks_one]
  have hy : Zi * Y = vcat ((2 / 65 : ℝ) • R) ((1 / 260 : ℝ) • R) := by
    simp only [Zi, Y, blocks_mul_vcat, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      I₀, Matrix.one_mul, Matrix.mul_zero, add_zero]
    congr 1 <;> module
  have hy₂ : Zi * (Zi * Y) = vcat ((126 / 4225 : ℝ) • R) ((32 / 4225 : ℝ) • R) := by
    rw [hy]
    simp only [Zi, blocks_mul_vcat, Matrix.smul_mul, Matrix.mul_smul, smul_smul, I₀, Matrix.one_mul]
    congr 1 <;> module
  have hQfirst : Di * Q = vcat Q₀ (Zi * Y) := by
    simp [Di, Q, blocks_mul_vcat]
  have hQsecond : Di * (Di * Q) = vcat Q₀ (Zi * (Zi * Y)) := by
    rw [hQfirst]
    simp [Di, blocks_mul_vcat]
  have hQ : Qᵀ * Di * Q = H := by
    rw [Matrix.mul_assoc, hQfirst]
    change (vcat Q₀ Y)ᵀ * vcat Q₀ (Zi * Y) = H
    rw [vcat_gram, hQ₀', hy, show Y = vcat ((1 / 32 : ℝ) • R) 0 from rfl, vcat_gram]
    simp only [transpose_smul, transpose_zero, Matrix.zero_mul, add_zero,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    dsimp only [residualGram, P]
    module
  have hQ₂ : Qᵀ * Di * Di * Q = H - (1 / 33800 : ℝ) • P := by
    rw [Matrix.mul_assoc (Qᵀ * Di) Di Q, Matrix.mul_assoc Qᵀ Di (Di * Q), hQsecond]
    change (vcat Q₀ Y)ᵀ * vcat Q₀ (Zi * (Zi * Y)) = _
    rw [vcat_gram, hQ₀', hy₂, show Y = vcat ((1 / 32 : ℝ) • R) 0 from rfl, vcat_gram]
    simp only [transpose_smul, transpose_zero, Matrix.zero_mul, add_zero,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    dsimp only [residualGram, P]
    module
  let Zd := fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ)
    ((1 / 8 : ℝ) • I₀) ((-1 / 8 : ℝ) • I₀) 0
  let Dd := fromBlocks (0 : Matrix (Pair m) (Pair m) ℝ) 0 0 Zd
  have hDZ : D = 1 + Dd := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [D, Z, Dd, Zd, I₀, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply]
  let A : Matrix (Whole m) (Whole m) ℝ := fromBlocks Dd Q (-Qᵀ) K
  have hsk : Aᵀ = -A := by
    have hdd : Ddᵀ = -Dd := by
      ext i j
      rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
        simp [Dd, Zd, I₀, Matrix.one_apply, Matrix.neg_apply, Matrix.smul_apply, eq_comm] <;> split_ifs <;> norm_num
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · exact congrArg (fun X : Matrix (Head m) (Head m) ℝ => X i j) hdd
    · rfl
    · change Q j i = -(-(Qᵀ i j))
      simp
    · exact congrArg (fun X : Matrix (Pair m) (Pair m) ℝ => X i j) hK
  have hY : ‖Y‖ ≤ 1 / 16 := by
    apply (norm_vcat _ _).trans
    rw [norm_zero, add_zero, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/32)]
    linarith only [crossR_norm m]
  have hQsmall : ‖Q‖ ≤ 1 / 4 + 1 / 16 :=
    (norm_vcat _ _).trans (add_le_add hQ₀norm hY)
  have hDd : ‖Dd‖ ≤ 1 / 4 := by
    have hZd : ‖Zd‖ ≤ 1/4 := by
      apply (norm_blocks _ _ _ _).trans
      simp only [norm_zero, zero_add, add_zero, norm_smul]
      rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/8),
        Real.norm_of_nonpos (by norm_num : (-1/8 : ℝ) ≤ 0)]
      linarith only [norm_one_le' (n := Fin m)]
    exact (norm_blocks _ _ _ _).trans (by simpa only [norm_zero, zero_add, add_zero] using hZd)
  refine ⟨A,hsk,?_,?_⟩
  · apply (norm_blocks _ _ _ _).trans_lt
    rw [norm_neg, norm_transpose]
    linarith only [hDd, hKsmall, hQsmall]
  · intro L U hL hU heq
    have he : 1 + A = fromBlocks D Q (-Qᵀ) (1 + K) := by
      rw [hDZ]
      ext i j
      cases i <;> cases j <;> simp [A, Matrix.one_apply, Matrix.add_apply]
    rw [he] at heq
    have hs := schur_equation D Di Q (1 + K) hD hDi L U hL hU heq
    rw [hQ, hQ₂, ← hSK] at hs
    intro i j
    have hij := congrArg (fun X : Matrix (Pair m) (Pair m) ℝ => X (Sum.inr i) (Sum.inl j)) hs
    have hh : H (Sum.inr i) (Sum.inl j) = 0 := hHz _ _ (by simp [S]) (by simp [S]) (by simp)
    simpa [S, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hh, P, R, crossR_gram]
      using hij

end OMA.Mo387302


open scoped Matrix Matrix.Norms.L2Operator BigOperators
open Matrix

namespace OMA.Mo387302

noncomputable def pairIndex (m : ℕ) : Pair m ≃ Fin (2 * m) :=
  Equiv.ofBijective
    (fun i => match i with
      | Sum.inl j => ⟨2 * j.val, by omega⟩
      | Sum.inr j => ⟨2 * j.val + 1, by omega⟩)
    (by
      constructor
      · intro i j h
        have hv := congrArg Fin.val h
        rcases i with i | i <;> rcases j with j | j
        · change 2 * i.val = 2 * j.val at hv
          exact congrArg Sum.inl (Fin.ext (by omega))
        · change 2 * i.val = 2 * j.val + 1 at hv
          omega
        · change 2 * i.val + 1 = 2 * j.val at hv
          omega
        · change 2 * i.val + 1 = 2 * j.val + 1 at hv
          exact congrArg Sum.inr (Fin.ext (by omega))
      · intro j
        have h : j.val / 2 < m := by omega
        let k : Fin m := ⟨j.val / 2, h⟩
        by_cases he : j.val % 2 = 0
        · refine ⟨Sum.inl k, Fin.ext ?_⟩
          change 2 * (j.val / 2) = j.val
          omega
        · refine ⟨Sum.inr k, Fin.ext ?_⟩
          change 2 * (j.val / 2) + 1 = j.val
          omega)

abbrev FullDim (m : ℕ) := (2*m + 2*m) + 2*m

noncomputable def headIndex (m : ℕ) : Head m ≃ Fin (2*m + 2*m) :=
  (Equiv.sumCongr (pairIndex m) (pairIndex m)).trans finSumFinEquiv

noncomputable def wholeIndex (m : ℕ) : Whole m ≃ Fin (FullDim m) :=
  (Equiv.sumCongr (headIndex m) (pairIndex m)).trans finSumFinEquiv

lemma whole_head_lt_tail {m : ℕ} (i : Head m) (j : Pair m) :
    wholeIndex m (Sum.inl i) < wholeIndex m (Sum.inr j) := by
  have hi := (headIndex m i).isLt
  change (wholeIndex m (Sum.inl i)).val < (wholeIndex m (Sum.inr j)).val
  simp only [wholeIndex, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.val_castAdd]
  omega

lemma whole_x_val {m : ℕ} (i : Fin m) :
    (wholeIndex m (Sum.inr (Sum.inl i))).val = (2*m + 2*m) + 2*i.val := by
  simp only [wholeIndex, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right,
    Fin.val_natAdd] <;> rfl

lemma whole_y_val {m : ℕ} (i : Fin m) :
    (wholeIndex m (Sum.inr (Sum.inr i))).val = (2*m + 2*m) + (2*i.val + 1) := by
  simp only [wholeIndex, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right,
    Fin.val_natAdd] <;> rfl

lemma solution_smallA {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ‖A‖ < 1) :
    ∃ L U : Matrix (Fin n) (Fin n) ℝ, StrictLower L ∧ Upper U ∧
      L * (1 + A) + (1 + A) * U = 1 := by
  apply exists_triangular _ 1 (norm_diff_isUnit hA)
  intro i
  let e : Prefix i ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  have he : prefixMat (1 + A) i = 1 + A.submatrix e e := by
    ext j k
    have hjk : (j.val = k.val) ↔ j = k := Subtype.val_injective.eq_iff
    simp [prefixMat, e, Matrix.add_apply, Matrix.one_apply, hjk]
  rw [he]
  exact norm_diff_isUnit ((norm_sub A e e).trans_lt hA)

abbrev UniformBound (C : ℝ) : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (A L U : Matrix (Fin n) (Fin n) ℝ),
      A.transpose = -A → ‖A‖ < 1 →
      StrictLower L → Upper U →
      L * (1 + A) + (1 + A) * U = 1 →
      ‖L‖ + ‖U‖ ≤ C * Real.log n

lemma lift_bound (m : ℕ) (hm : 0 < m) (B : Matrix (Fin m) (Fin m) ℝ)
    (hB : ‖B - (65 / 64 : ℝ) • 1‖ ≤ 1 / 256) (C : ℝ) (hC : UniformBound C) :
    ∃ T : Matrix (Fin m) (Fin m) ℝ, ‖T‖ ≤ C * Real.log (FullDim m) ∧
      (∀ i j, i < j → T i j = 0) ∧
      ∀ i j, j ≤ i → (T * B) i j = (1 / 33800 : ℝ) * (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
  classical
  obtain ⟨A,hA,hAn,hSchur⟩ := embed_schur m B hB
  let e := wholeIndex m
  let back := Matrix.reindexAlgEquiv ℝ ℝ e.symm
  let A' := back.symm A
  have hAn' : ‖A'‖ < 1 := (norm_sub A e.symm.toEmbedding e.symm.toEmbedding).trans_lt hAn
  have hA' : (A')ᵀ = -A' := by
    ext i j
    exact congrArg (fun T : Matrix (Whole m) (Whole m) ℝ => T (e.symm i) (e.symm j)) hA
  obtain ⟨L', U', hL', hU', hEq'⟩ := solution_smallA A' hAn'
  have hBound := hC (FullDim m) (by simp only [FullDim]; omega) A' L' U' hA' hAn' hL' hU' hEq'
  let L := back L'
  let U := back U'
  have heq : L * (1 + A) + (1 + A) * U = 1 := by
    have h := congrArg back hEq'
    simpa only [map_add, map_mul, map_one, AlgEquiv.apply_symm_apply, A', L, U] using h
  have hL12 : L.toBlocks₁₂ = 0 := by
    ext i j
    exact hL' _ _ (whole_head_lt_tail i j).le
  have hU21 : U.toBlocks₂₁ = 0 := by
    ext i j
    exact hU' _ _ (whole_head_lt_tail j i)
  let T := L.toBlocks₂₂.toBlocks₂₁
  refine ⟨T,?_,?_,?_⟩
  · let eL : Fin m ↪ Fin (FullDim m) :=
      (((rightEmb (Fin m) (Fin m)).trans (rightEmb (Head m) (Pair m))).trans e.toEmbedding)
    let eR : Fin m ↪ Fin (FullDim m) :=
      (((leftEmb (Fin m) (Fin m)).trans (rightEmb (Head m) (Pair m))).trans e.toEmbedding)
    exact (norm_sub L' eL eR).trans (by linarith only [hBound,norm_nonneg U'])
  · intro i j hij
    apply hL'
    change e (Sum.inr (Sum.inr i)) ≤ e (Sum.inr (Sum.inl j))
    change (e (Sum.inr (Sum.inr i))).val ≤ (e (Sum.inr (Sum.inl j))).val
    dsimp only [e]
    rw [whole_x_val, whole_y_val]
    omega
  · intro i j hji
    let S : Matrix (Pair m) (Pair m) ℝ :=
      fromBlocks B 0 0 ((65 / 64 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ))
    have hE := hSchur L U hL12 hU21 heq i j
    have h₁ : (L.toBlocks₂₂ * S).toBlocks₂₁ = T * B := by
      conv_lhs => rw [← fromBlocks_toBlocks L.toBlocks₂₂]
      simp [S, T, fromBlocks_multiply]
    have h₂ : (S * U.toBlocks₂₂).toBlocks₂₁ = (65 / 64 : ℝ) • U.toBlocks₂₂.toBlocks₂₁ := by
      conv_lhs => rw [← fromBlocks_toBlocks U.toBlocks₂₂]
      simp [S, fromBlocks_multiply, Matrix.smul_mul]
    have hz : U.toBlocks₂₂.toBlocks₂₁ i j = 0 := by
      apply hU'
      change (e (Sum.inr (Sum.inl j))).val < (e (Sum.inr (Sum.inr i))).val
      dsimp only [e]
      rw [whole_x_val, whole_y_val]
      omega
    change (L.toBlocks₂₂ * S).toBlocks₂₁ i j + (S * U.toBlocks₂₂).toBlocks₂₁ i j = _ at hE
    simpa only [h₁, h₂, Matrix.smul_apply, hz, smul_zero, add_zero] using hE

end OMA.Mo387302


open scoped Matrix Matrix.Norms.L2Operator BigOperators
open Matrix

namespace OMA.Mo387302

noncomputable def scaleC : ℝ := (65 / 64 : ℝ) * amplitude

noncomputable def Bmat (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := scaleC • cauchy alpha

lemma scaleC_pos : 0 < scaleC := by
  unfold scaleC
  linarith only [amplitude_pos]

lemma scaleC_le : scaleC ≤ 2 := by
  unfold scaleC
  linarith only [amplitude_le_one]

lemma Bmat_close (m : ℕ) : ‖Bmat m - (65/64 : ℝ) • 1‖ ≤ 1/256 :=
  scaled_cauchy_bound m

lemma Bmat_unit (m : ℕ) : IsUnit (Bmat m) := by
  have he : Bmat m = 1 + (Bmat m - 1) := by abel
  rw [he]
  apply norm_diff_isUnit
  have he' : Bmat m - 1 = (Bmat m - (65/64 : ℝ) • 1) + (1/64 : ℝ) • 1 := by module
  rw [he']
  apply (norm_add_le _ _).trans_lt
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/64)]
  linarith only [Bmat_close m, norm_one_le' (n := Fin m)]

lemma sum_front {m : ℕ} (i : Fin m) (f : Fin m → ℝ)
    (hf : ∀ j, i < j → f j = 0) :
    (∑ j, f j) = ∑ j : Fin (i.val + 1), f (Fin.castLEEmb i.isLt j) := by
  let e : Fin (i.val + 1) ↪ Fin m := Fin.castLEEmb i.isLt
  change (∑ j, f j) = ∑ j, f (e j)
  rw [← Finset.sum_map]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  apply hf
  by_contra! h
  apply hj
  refine Finset.mem_map.mpr ⟨⟨j.val, ?_⟩, Finset.mem_univ _, ?_⟩
  · change j.val ≤ i.val at h
    omega
  · rfl

lemma cross_row_growth {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ)
    (hT : ∀ i j, i < j → T i j = 0)
    (hTB : ∀ i j, j ≤ i → (T * Bmat m) i j = (1/33800 : ℝ) * (1 : Matrix (Fin m) (Fin m) ℝ) i j)
    (i : Fin m) :
    (T *ᵥ (fun _ => (1 : ℝ))) i = (1/33800 : ℝ) * growth alpha i.val / scaleC := by
  let e : Fin (i.val + 1) ↪ Fin m := Fin.castLEEmb i.isLt
  let B := Bmat (i.val + 1)
  let r : Fin (i.val + 1) → ℝ := fun j => T i (e j)
  let l : Fin (i.val + 1) := Fin.last i.val
  have hl : e l = i := Fin.ext rfl
  have he (x y : Fin (i.val + 1)) : B x y = Bmat m (e x) (e y) := rfl
  have hr : r ᵥ* B = Pi.single l (1/33800 : ℝ) := by
    funext j
    change (∑ k, r k * B k j) = _
    have hji : e j ≤ i := by
      change j.val ≤ i.val
      omega
    have hzero (k : Fin m) (hk : i < k) : T i k * Bmat m k (e j) = 0 := by simp [hT i k hk]
    have hh := sum_front i (fun k => T i k * Bmat m k (e j)) hzero
    change (∑ k, T i k * Bmat m k (e j)) = ∑ k, T i (e k) * Bmat m (e k) (e j) at hh
    rw [show (∑ k, r k * B k j) = ∑ k, T i (e k) * Bmat m (e k) (e j) from rfl, ← hh]
    change (T * Bmat m) i (e j) = _
    have heq : i = e j ↔ l = j :=
      ⟨fun h => e.injective (hl.trans h), fun h => hl.symm.trans (congrArg e h)⟩
    rw [hTB _ _ hji, Matrix.one_apply, Pi.single_apply]
    by_cases h : l = j
    · rw [if_pos (heq.mpr h), if_pos h.symm, mul_one]
    · rw [if_neg (mt heq.mp h), if_neg (Ne.symm h), mul_zero]
  let z : Fin (i.val + 1) → ℝ := B⁻¹ *ᵥ (fun _ => (1 : ℝ))
  have hBu : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp (Bmat_unit _)
  have hz : B *ᵥ z = fun _ => (1 : ℝ) := by
    change B *ᵥ (B⁻¹ *ᵥ (fun _ => (1 : ℝ))) = _
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hBu, one_mulVec]
  have hC (j : Fin (i.val + 1)) :
      (∑ k, cauchy alpha j k * (scaleC * z k)) = 1 := by
    have hh := congrFun hz j
    change (∑ k, (scaleC * cauchy alpha j k) * z k) = 1 at hh
    rw [← hh]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hlast := cauchy_last alpha_pos alpha_lt_one (fun k => scaleC * z k) hC
  change scaleC * z l = growth alpha i.val at hlast
  have hzl : z l = growth alpha i.val / scaleC :=
    (eq_div_iff scaleC_pos.ne').mpr (by rw [mul_comm, hlast])
  have hRow : (T *ᵥ (fun _ => (1 : ℝ))) i = r ⬝ᵥ (fun _ => (1 : ℝ)) := by
    simpa only [Matrix.mulVec, dotProduct, mul_one] using sum_front i (T i) (hT i)
  rw [hRow, ← hz, dotProduct_mulVec, hr]
  simp [dotProduct, Pi.single_apply, hzl, mul_div_assoc]

lemma norm_cross_lower (k : ℕ) (T : Matrix (Fin (2 ^ (k+1))) (Fin (2 ^ (k+1))) ℝ)
    (hT : ∀ i j, i < j → T i j = 0)
    (hTB : ∀ i j, j ≤ i → (T * Bmat (2 ^ (k+1))) i j =
      (1/33800 : ℝ) * (1 : Matrix (Fin (2 ^ (k+1))) (Fin (2 ^ (k+1))) ℝ) i j) :
    growth alpha (2 ^ k) / 135200 ≤ ‖T‖ := by
  let t : ℕ := 2 ^ k
  let m : ℕ := 2 ^ (k+1)
  have hm : m = 2*t := by dsimp [m,t]; rw [pow_succ]; omega
  have ht : (0 : ℝ) < t := by
    have hnat : 0 < t := by dsimp [t]; positivity
    exact_mod_cast hnat
  let g := growth alpha t
  have hg : 0 < g := lt_of_lt_of_le zero_lt_one (growth_one_le alpha_pos.le t)
  let v : Fin m → ℝ := fun _ => 1
  let w := T *ᵥ v
  let E : Fin t ↪ Fin m :=
    ⟨fun j => ⟨t + j.val, by have := j.isLt; omega⟩, fun j l h =>
      Fin.ext (by have hh := congrArg Fin.val h; change t + j.val = t + l.val at hh; omega)⟩
  have hW (j : Fin t) : g / 67600 ≤ w (E j) := by
    have he := cross_row_growth T hT hTB (E j)
    change w (E j) = (1/33800 : ℝ) * growth alpha (t + j.val) / scaleC at he
    rw [he]
    apply (le_div_iff₀ scaleC_pos).mpr
    have h₁ := growth_mono alpha_pos.le (show t ≤ t + j.val by omega)
    have h₂ := mul_le_mul_of_nonneg_left scaleC_le (show 0 ≤ g / 67600 by positivity)
    linarith only [h₁, h₂]
  have hU : (∑ i : Fin m, w i ^ 2) ≤ ‖T‖ ^ 2 * (m : ℝ) := by
    have hh := (sq_le_sq₀ (norm_nonneg (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin m)))
      (mul_nonneg (norm_nonneg T) (norm_nonneg _))).mpr (norm_action T v)
    rw [mul_pow, norm_square_eq, norm_square_eq] at hh
    simpa [v] using hh
  have hL : (t : ℝ) * (g / 67600) ^ 2 ≤ ∑ i : Fin m, w i ^ 2 := by
    calc
      _ = ∑ _j : Fin t, (g / 67600) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ j : Fin t, w (E j) ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        exact pow_le_pow_left₀ (by positivity) (hW j) 2
      _ = ∑ j ∈ (Finset.univ : Finset (Fin t)).map E, w j ^ 2 := by rw [Finset.sum_map]
      _ ≤ _ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hfin : (g / 67600) ^ 2 ≤ 2 * ‖T‖ ^ 2 := by
    apply le_of_mul_le_mul_left _ ht
    have hmc : (m : ℝ) = 2 * (t : ℝ) := by exact_mod_cast hm
    rw [hmc] at hU
    nlinarith only [hU, hL]
  have hfin' : g / 67600 ≤ 2 * ‖T‖ := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [hfin, sq_nonneg ‖T‖]
  change g / 135200 ≤ ‖T‖
  linarith only [hfin']

lemma no_uniform_bound (C : ℝ) (hC : UniformBound C) : False := by
  let C' : ℝ := max C 0
  have hC'n : 0 ≤ C' := le_max_right _ _
  have hC' : UniformBound C' := by
    intro n hn A L U hA hAn hL hU heq
    have hlog : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    exact (hC n hn A L U hA hAn hL hU heq).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog)
  let b := alpha / 2
  let d := b ^ 2 / 135200
  have hb : 0 < b := div_pos alpha_pos (by norm_num)
  have hd : 0 < d := div_pos (pow_pos hb _) (by norm_num)
  obtain ⟨j,hj⟩ := exists_nat_gt (max 1 (8 * C' / d))
  have hja : (1 : ℝ) < j := (le_max_left _ _).trans_lt hj
  have hjd : 8 * C' < (j : ℝ) * d := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hj)
  let k : ℕ := 2 * j
  let m : ℕ := 2 ^ (k+1)
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨T,hTn,hT,hTB⟩ := lift_bound m hm (Bmat m) (Bmat_close m) C' hC'
  have hlow := norm_cross_lower k T hT hTB
  have hp := growth_pow_two alpha_pos.le k
  have hBern := bernoulli_real hb.le j
  have hpow : ((j : ℝ) * b) ^ 2 ≤ (1 + b) ^ k := by
    dsimp only [k]
    rw [two_mul, pow_add, ← pow_two]
    apply pow_le_pow_left₀ (by positivity) _ 2
    linarith only [hBern]
  have hquadratic : d * (j : ℝ) ^ 2 ≤ ‖T‖ := by
    have hh := hpow.trans (show (1+b)^k ≤ growth alpha (2^k) from hp)
    have hh' := div_le_div_of_nonneg_right hh (by norm_num : (0 : ℝ) ≤ 135200)
    exact (by
      calc
        d * (j : ℝ)^2 = ((j : ℝ)*b)^2 / 135200 := by dsimp [d]; ring
        _ ≤ ‖T‖ := hh'.trans hlow)
  have hdime : FullDim m = 6 * m := by simp only [FullDim]; omega
  have hmc : (m : ℝ) = (2 : ℝ) ^ (k+1) := by
    simp only [m, Nat.cast_pow, Nat.cast_ofNat]
  have hlog : Real.log (FullDim m : ℝ) ≤ 8 * (j : ℝ) := by
    rw [hdime, Nat.cast_mul, Nat.cast_ofNat, hmc]
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h₆ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    have h₂ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (k+1) : (0 : ℝ) ≤ (k+1 : ℕ))
    push_cast at h₃
    simp only [k, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    simp only [k, Nat.cast_mul, Nat.cast_ofNat] at h₃
    linarith only [h₆,h₃,hja]
  have hlin : ‖T‖ ≤ C' * (8 * (j : ℝ)) :=
    hTn.trans (mul_le_mul_of_nonneg_left hlog hC'n)
  have hcontra := mul_lt_mul_of_pos_right hjd (show (0 : ℝ) < j by linarith only [hja])
  nlinarith only [hlin,hquadratic,hcontra]

end OMA.Mo387302

open scoped Matrix Matrix.Norms.L2Operator
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_387302.main) := by
  rintro ⟨C,hC⟩
  apply OMA.Mo387302.no_uniform_bound C
  intro n hn A L U hA hAn hL hU heq
  rw [← OMA.Mo387302.spec_eq, ← OMA.Mo387302.spec_eq]
  exact hC n hn A L U hA (by rwa [OMA.Mo387302.spec_eq]) hL hU heq
