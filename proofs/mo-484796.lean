import OMAStatements.S_mo_484796

namespace OMA.P_mo_484796

open OMA.S_mo_484796

-- Frobenius norm squared via trace(A^T * A).
private lemma trace_transpose_mul_self_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace (A.transpose * A) = ∑ i : Fin d, ∑ j : Fin d, (A j i) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma trace_transpose_mul_self_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ Matrix.trace (A.transpose * A) := by
  rw [trace_transpose_mul_self_eq]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

private lemma trace_transpose_mul_self_eq_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace (A.transpose * A) = 0 ↔ A = 0 := by
  rw [trace_transpose_mul_self_eq]
  constructor
  · intro h
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg (A j i)).mp h
    ext j i
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (A k i)).mp
      (h1 i (Finset.mem_univ i))
    exact sq_eq_zero_iff.mp (h2 j (Finset.mem_univ j))
  · rintro rfl
    simp

-- Bracket and trace identities.
private lemma matBracket_self {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    matBracket A A = 0 := by
  simp [matBracket]

private lemma matBracket_anticomm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    matBracket A B = -matBracket B A := by
  simp [matBracket]

private lemma matBracket_add_left {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℝ) :
    matBracket (A + B) C = matBracket A C + matBracket B C := by
  simp only [matBracket, add_mul, mul_add]
  abel

private lemma matBracket_add_right {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℝ) :
    matBracket A (B + C) = matBracket A B + matBracket A C := by
  simp only [matBracket, add_mul, mul_add]
  abel

private lemma matBracket_sub_right {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℝ) :
    matBracket A (B - C) = matBracket A B - matBracket A C := by
  simp only [matBracket, sub_mul, mul_sub]
  abel

private lemma matBracket_smul_left {d : ℕ} (r : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    matBracket (r • A) B = r • matBracket A B := by
  simp [matBracket, smul_sub]

private lemma matBracket_smul_right {d : ℕ} (r : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    matBracket A (r • B) = r • matBracket A B := by
  simp [matBracket, smul_sub]

private lemma trace_bracket_mul_self {d : ℕ} (K X : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace (matBracket K X * X) = 0 := by
  simp only [matBracket, sub_mul, Matrix.trace_sub]
  rw [Matrix.trace_mul_cycle K X X, sub_self]

private lemma trace_bracket_mul {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace (matBracket A B * C) = Matrix.trace (A * matBracket B C) := by
  simp only [matBracket, sub_mul, mul_sub, Matrix.trace_sub]
  rw [Matrix.trace_mul_cycle B A C, Matrix.trace_mul_cycle C B A, Matrix.mul_assoc, Matrix.mul_assoc]

-- Part 1: Cartan bracket relations and non-positive sectional curvature pairing.
private lemma part1_cartan_curvature {d : ℕ} (X Y Z : Matrix (Fin d) (Fin d) ℝ)
    (hX : isInP X) (hY : isInP Y) (hZ : isInP Z) :
    isInK (matBracket X Y) ∧
    isInP (matBracket (matBracket X Y) Z) ∧
    Matrix.trace (matBracket (matBracket X Y) X * Y) =
      -Matrix.trace ((matBracket X Y).transpose * matBracket X Y) ∧
    Matrix.trace (matBracket (matBracket X Y) X * Y) ≤ 0 ∧
    (Matrix.trace (matBracket (matBracket X Y) X * Y) = 0 ↔ matBracket X Y = 0) := by
  have hK : isInK (matBracket X Y) := by
    simp only [isInK, matBracket, Matrix.transpose_sub, Matrix.transpose_mul, hX.1, hY.1, neg_sub]
  have hKt : (matBracket X Y).transpose = -matBracket X Y := hK
  have hP : isInP (matBracket (matBracket X Y) Z) := by
    constructor
    · rw [matBracket, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        hZ.1, hKt, Matrix.mul_neg, Matrix.neg_mul, neg_sub_neg]
    · rw [matBracket, Matrix.trace_sub, Matrix.trace_mul_comm (matBracket X Y) Z, sub_self]
  have hcurv : Matrix.trace (matBracket (matBracket X Y) X * Y) =
      -Matrix.trace ((matBracket X Y).transpose * matBracket X Y) := by
    rw [trace_bracket_mul, hKt, Matrix.neg_mul, Matrix.trace_neg, neg_neg]
  have hle : Matrix.trace (matBracket (matBracket X Y) X * Y) ≤ 0 := by
    rw [hcurv]
    exact neg_nonpos.mpr (trace_transpose_mul_self_nonneg (matBracket X Y))
  have heq0 : Matrix.trace (matBracket (matBracket X Y) X * Y) = 0 ↔ matBracket X Y = 0 := by
    rw [hcurv, neg_eq_zero, trace_transpose_mul_self_eq_zero]
  exact ⟨hK, hP, hcurv, hle, heq0⟩

-- Part 2: Exact equivalence between 2D Lie triple systems and Cartan-invariant sl_2(R)-triples.
private lemma mem_span_pair_iff {M : Type*} [AddCommGroup M] [Module ℝ M] {A B C : M} :
    C ∈ Submodule.span ℝ ({A, B} : Set M) ↔ ∃ a b : ℝ, a • A + b • B = C := by
  rw [Submodule.mem_span_pair]

private lemma part2_lie_triple_iff_sl2 {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℝ)
    (hX : isInP X) (hY : isInP Y)
    (hXX : Matrix.trace (X * X) = 1) (hYY : Matrix.trace (Y * Y) = 1)
    (hXY : Matrix.trace (X * Y) = 0) (hne : matBracket X Y ≠ 0) :
    let k : ℝ := Matrix.trace ((matBracket X Y).transpose * matBracket X Y)
    0 < k ∧
    (isLieTriple2D X Y ↔
      (matBracket (matBracket X Y) X = (-k) • Y ∧
       matBracket (matBracket X Y) Y = k • X)) ∧
    (isLieTriple2D X Y ↔
      ∃ H E F : Matrix (Fin d) (Fin d) ℝ,
        isCartanSl2Triple H E F ∧
        X ∈ Submodule.span ℝ ({H, E + F} : Set (Matrix (Fin d) (Fin d) ℝ)) ∧
        Y ∈ Submodule.span ℝ ({H, E + F} : Set (Matrix (Fin d) (Fin d) ℝ))) := by
  set K : Matrix (Fin d) (Fin d) ℝ := matBracket X Y
  set k : ℝ := Matrix.trace (K.transpose * K)
  have hK : isInK K := (part1_cartan_curvature X Y X hX hY hX).1
  have hk_pos : 0 < k := by
    have hnn := trace_transpose_mul_self_nonneg K
    have hne0 : k ≠ 0 := mt (trace_transpose_mul_self_eq_zero K).mp hne
    exact lt_of_le_of_ne hnn (Ne.symm hne0)
  have hYX : Matrix.trace (Y * X) = 0 := by rw [Matrix.trace_mul_comm, hXY]
  have hcurvX : Matrix.trace (matBracket K X * Y) = -k :=
    (part1_cartan_curvature X Y X hX hY hX).2.2.1
  have hcurvY : Matrix.trace (matBracket K Y * X) = k := by
    have hKt : K.transpose = -K := hK
    rw [trace_bracket_mul, matBracket_anticomm Y X, Matrix.mul_neg, Matrix.trace_neg]
    change -(Matrix.trace (K * K)) = Matrix.trace (K.transpose * K)
    rw [hKt, Matrix.neg_mul, Matrix.trace_neg]
  have hiff1 : isLieTriple2D X Y ↔ (matBracket K X = (-k) • Y ∧ matBracket K Y = k • X) := by
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨a, b, hab⟩ := mem_span_pair_iff.mp h1
      obtain ⟨c, e, hce⟩ := mem_span_pair_iff.mp h2
      change a • X + b • Y = matBracket K X at hab
      change c • X + e • Y = matBracket K Y at hce
      have ha : a = 0 := by
        have ht := congr_arg (fun M => Matrix.trace (M * X)) hab
        simp only [add_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul, hXX, hYX, smul_eq_mul,
          mul_one, mul_zero, add_zero, trace_bracket_mul_self] at ht
        exact ht
      have hb : b = -k := by
        have ht := congr_arg (fun M => Matrix.trace (M * Y)) hab
        simp only [add_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul, hXY, hYY, smul_eq_mul,
          mul_one, mul_zero, zero_add, hcurvX] at ht
        exact ht
      have hc : c = k := by
        have ht := congr_arg (fun M => Matrix.trace (M * X)) hce
        simp only [add_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul, hXX, hYX, smul_eq_mul,
          mul_one, mul_zero, add_zero, hcurvY] at ht
        exact ht
      have he : e = 0 := by
        have ht := congr_arg (fun M => Matrix.trace (M * Y)) hce
        simp only [add_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul, hXY, hYY, smul_eq_mul,
          mul_one, mul_zero, zero_add, trace_bracket_mul_self] at ht
        exact ht
      rw [ha, hb, zero_smul, zero_add] at hab
      rw [hc, he, zero_smul, add_zero] at hce
      exact ⟨hab.symm, hce.symm⟩
    · rintro ⟨h1, h2⟩
      constructor
      · rw [h1]
        exact mem_span_pair_iff.mpr ⟨0, -k, by simp⟩
      · rw [h2]
        exact mem_span_pair_iff.mpr ⟨k, 0, by simp⟩
  have hiff2 : isLieTriple2D X Y ↔
      ∃ H E F : Matrix (Fin d) (Fin d) ℝ,
        isCartanSl2Triple H E F ∧
        X ∈ Submodule.span ℝ ({H, E + F} : Set (Matrix (Fin d) (Fin d) ℝ)) ∧
        Y ∈ Submodule.span ℝ ({H, E + F} : Set (Matrix (Fin d) (Fin d) ℝ)) := by
    constructor
    · intro hlt
      obtain ⟨hKX, hKY⟩ := hiff1.mp hlt
      set c : ℝ := Real.sqrt k
      have hc_pos : 0 < c := Real.sqrt_pos.mpr hk_pos
      have hc_ne : c ≠ 0 := ne_of_gt hc_pos
      have hk_ne : k ≠ 0 := ne_of_gt hk_pos
      have hcsq : c * c = k := Real.mul_self_sqrt (le_of_lt hk_pos)
      set H : Matrix (Fin d) (Fin d) ℝ := (2 / c) • X
      set E : Matrix (Fin d) (Fin d) ℝ := (1 / c) • Y + (1 / k) • K
      set F : Matrix (Fin d) (Fin d) ℝ := (1 / c) • Y - (1 / k) • K
      have hXK : matBracket X K = k • Y := by
        rw [matBracket_anticomm, hKX, neg_smul, neg_neg]
      have hYK : matBracket Y K = (-k) • X := by
        rw [matBracket_anticomm, hKY, neg_smul]
      refine ⟨H, E, F, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · simp only [H, E, matBracket_smul_left, matBracket_add_right, matBracket_smul_right, hXK,
          smul_add, smul_smul]
        change (1 / c * (2 / c)) • K + (1 / k * (2 / c * k)) • Y =
          (2 * (1 / c)) • Y + (2 * (1 / k)) • K
        rw [add_comm]
        congr 1
        · congr 1; field_simp [hc_ne, hk_ne]
        · congr 1; field_simp [hc_ne, hk_ne]; linarith [hcsq]
      · simp only [H, F, matBracket_smul_left, matBracket_sub_right, matBracket_smul_right, hXK,
          smul_sub, smul_smul]
        change (1 / c * (2 / c)) • K - (1 / k * (2 / c * k)) • Y =
          (-2 * (1 / c)) • Y - (-2 * (1 / k)) • K
        have h1 : 1 / c * (2 / c) = -(-2 * (1 / k)) := by
          field_simp [hc_ne, hk_ne]; linarith [hcsq]
        have h2 : 1 / k * (2 / c * k) = -(-2 * (1 / c)) := by
          field_simp [hc_ne, hk_ne]
        rw [h1, h2]
        simp only [neg_smul]
        abel
      · have hEF_calc : matBracket E F =
            ((1 / c) * (1 / k) * k + (1 / k) * (1 / c) * k) • X := by
          dsimp only [E, F]
          rw [matBracket_add_left, matBracket_sub_right, matBracket_sub_right,
            matBracket_smul_left, matBracket_smul_left, matBracket_smul_left, matBracket_smul_left,
            matBracket_smul_right, matBracket_smul_right, matBracket_smul_right,
            matBracket_smul_right, matBracket_self, matBracket_self, hYK, hKY]
          simp only [smul_zero, zero_sub, sub_zero, neg_smul, smul_neg, neg_neg, smul_smul,
            ← add_smul]
          congr 1; ring
        rw [hEF_calc]
        dsimp only [H]
        congr 1
        field_simp [hc_ne, hk_ne]
        ring
      · simp only [H, Matrix.transpose_smul, hX.1]
      · have hKt : K.transpose = -K := hK
        simp only [E, F, Matrix.transpose_add, Matrix.transpose_smul, hY.1, hKt, smul_neg,
          sub_eq_add_neg]
      · refine mem_span_pair_iff.mpr ⟨c / 2, 0, ?_⟩
        simp only [H, zero_smul, add_zero, smul_smul]
        have h1 : c / 2 * (2 / c) = 1 := by field_simp [hc_ne]
        rw [h1, one_smul]
      · refine mem_span_pair_iff.mpr ⟨0, c / 2, ?_⟩
        have hEF : E + F = (2 / c) • Y := by
          simp only [E, F]
          have hsub : (1 / c) • Y + (1 / k) • K + ((1 / c) • Y - (1 / k) • K) =
              (1 / c + 1 / c) • Y := by
            rw [add_smul]; abel
          rw [hsub]
          congr 1
          ring
        rw [hEF, zero_smul, zero_add, smul_smul]
        have h1 : c / 2 * (2 / c) = 1 := by field_simp [hc_ne]
        rw [h1, one_smul]
    · rintro ⟨H, E, F, ⟨hHE, hHF, hEF, _, _⟩, hXmem, hYmem⟩
      obtain ⟨a₁, b₁, hXeq⟩ := mem_span_pair_iff.mp hXmem
      obtain ⟨a₂, b₂, hYeq⟩ := mem_span_pair_iff.mp hYmem
      have hHS : matBracket H (E + F) = (2 : ℝ) • (E - F) := by
        rw [matBracket_add_right, hHE, hHF, smul_sub, neg_smul, sub_eq_add_neg]
      have hSH : matBracket (E + F) H = (-2 : ℝ) • (E - F) := by
        rw [matBracket_anticomm, hHS, neg_smul]
      have hKH : matBracket (E - F) H = (-2 : ℝ) • (E + F) := by
        rw [matBracket_anticomm, matBracket_sub_right, hHE, hHF, smul_add, neg_smul, sub_neg_eq_add,
          neg_add]
        simp only [neg_smul]
      have hKS : matBracket (E - F) (E + F) = (2 : ℝ) • H := by
        rw [sub_eq_add_neg, matBracket_add_left, matBracket_add_right, matBracket_add_right,
          matBracket_self, hEF]
        have h1 : matBracket (-F) E = H := by
          rw [← neg_one_smul ℝ F, matBracket_smul_left, matBracket_anticomm F E, hEF,
            neg_one_smul, neg_neg]
        have h2 : matBracket (-F) F = 0 := by
          rw [← neg_one_smul ℝ F, matBracket_smul_left, matBracket_self, smul_zero]
        rw [h1, h2, zero_add, add_zero, two_smul]
      have hKeq : K = (2 * (a₁ * b₂ - a₂ * b₁)) • (E - F) := by
        change matBracket X Y = _
        rw [← hXeq, ← hYeq, matBracket_add_left, matBracket_add_right, matBracket_add_right,
          matBracket_smul_left, matBracket_smul_left, matBracket_smul_left, matBracket_smul_left,
          matBracket_smul_right, matBracket_smul_right, matBracket_smul_right,
          matBracket_smul_right, matBracket_self, matBracket_self, hHS, hSH]
        simp only [smul_zero, zero_add, add_zero, smul_smul, ← add_smul]
        congr 1
        ring
      have hdet : a₁ * b₂ - a₂ * b₁ ≠ 0 := by
        intro h0
        apply hne
        rw [hKeq, h0, mul_zero, zero_smul]
      set S : Matrix (Fin d) (Fin d) ℝ := E + F
      have hH_mem : H ∈ Submodule.span ℝ ({X, Y} : Set (Matrix (Fin d) (Fin d) ℝ)) := by
        refine mem_span_pair_iff.mpr ⟨b₂ / (a₁ * b₂ - a₂ * b₁), -b₁ / (a₁ * b₂ - a₂ * b₁), ?_⟩
        rw [← hXeq, ← hYeq]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have hlin : b₂ / (a₁ * b₂ - a₂ * b₁) * (a₁ * H i j + b₁ * S i j) +
            -b₁ / (a₁ * b₂ - a₂ * b₁) * (a₂ * H i j + b₂ * S i j) =
            H i j * ((a₁ * b₂ - a₂ * b₁) / (a₁ * b₂ - a₂ * b₁)) := by ring
        change b₂ / (a₁ * b₂ - a₂ * b₁) * (a₁ * H i j + b₁ * S i j) +
          -b₁ / (a₁ * b₂ - a₂ * b₁) * (a₂ * H i j + b₂ * S i j) = H i j
        rw [hlin, div_self hdet, mul_one]
      have hS_mem : S ∈ Submodule.span ℝ ({X, Y} : Set (Matrix (Fin d) (Fin d) ℝ)) := by
        refine mem_span_pair_iff.mpr ⟨-a₂ / (a₁ * b₂ - a₂ * b₁), a₁ / (a₁ * b₂ - a₂ * b₁), ?_⟩
        rw [← hXeq, ← hYeq]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [hdet]
        ring
      have hKX_eq : matBracket K X =
          (2 * (a₁ * b₂ - a₂ * b₁)) • (a₁ • ((-2 : ℝ) • S) + b₁ • ((2 : ℝ) • H)) := by
        rw [hKeq, ← hXeq, matBracket_smul_left, matBracket_add_right,
          matBracket_smul_right, matBracket_smul_right, hKH, hKS]
      have hKY_eq : matBracket K Y =
          (2 * (a₁ * b₂ - a₂ * b₁)) • (a₂ • ((-2 : ℝ) • S) + b₂ • ((2 : ℝ) • H)) := by
        rw [hKeq, ← hYeq, matBracket_smul_left, matBracket_add_right,
          matBracket_smul_right, matBracket_smul_right, hKH, hKS]
      constructor
      · change matBracket K X ∈ _
        rw [hKX_eq]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hS_mem))
          (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hH_mem)))
      · change matBracket K Y ∈ _
        rw [hKY_eq]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hS_mem))
          (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hH_mem)))
  exact ⟨hk_pos, hiff1, hiff2⟩

-- Part 3: In d = 2, the standard Cartan sl_2(R)-triple spans all of p_2.
private lemma part3_dim2_universal :
    ∃ H E F : Matrix (Fin 2) (Fin 2) ℝ,
      isCartanSl2Triple H E F ∧
      ∀ X : Matrix (Fin 2) (Fin 2) ℝ, isInP X →
        X ∈ Submodule.span ℝ ({H, E + F} : Set (Matrix (Fin 2) (Fin 2) ℝ)) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
  let E : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  let F : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
  refine ⟨H, E, F, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [H, E, matBracket, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [H, F, matBracket, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [H, E, F, matBracket, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [H]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [E, F]
  · intro X hX
    have hsym : X 1 0 = X 0 1 := by
      have h := congr_fun (congr_fun hX.1 0) 1
      simpa [Matrix.transpose_apply] using h
    have htr : X 0 0 + X 1 1 = 0 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hX.2
    refine mem_span_pair_iff.mpr ⟨X 0 0, X 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, E, F] <;> linarith

-- Part 4a: Explicit non-commuting pair in p_3 failing the Lie triple condition.
private lemma part4_dim3_obstruction :
    ∃ X Y : Matrix (Fin 3) (Fin 3) ℝ,
      isInP X ∧ isInP Y ∧ matBracket X Y ≠ 0 ∧ ¬ isLieTriple2D X Y := by
  let X : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 0; 0, -1, 0; 0, 0, -1]
  let Y : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1; 0, 1, 0]
  refine ⟨X, Y, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [X]
  · simp [X, Matrix.trace, Matrix.diag, Fin.sum_univ_three]; norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Y]
  · simp [Y, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  · intro h0
    have h01 := congr_fun (congr_fun h0 0) 1
    norm_num [X, Y, matBracket, Matrix.mul_apply, Fin.sum_univ_three] at h01
  · intro hlt
    obtain ⟨a, b, hab⟩ := mem_span_pair_iff.mp hlt.1
    have h12 := congr_fun (congr_fun hab 1) 2
    have h01 := congr_fun (congr_fun hab 0) 1
    simp [X, Y, matBracket] at h12 h01
    linarith

-- Part 4b: Multiplicity in d = 3 (principal irreducible vs reducible block sl_2(R)-triples).
private lemma part4_dim3_multiplicity :
    ∃ (G H₁ E₁ F₁ H₂ E₂ F₂ : Matrix (Fin 3) (Fin 3) ℝ),
      isInP G ∧ G ≠ 0 ∧
      isCartanSl2Triple H₁ E₁ F₁ ∧ isCartanSl2Triple H₂ E₂ F₂ ∧
      G ∈ Submodule.span ℝ ({H₁, E₁ + F₁} : Set (Matrix (Fin 3) (Fin 3) ℝ)) ∧
      G ∈ Submodule.span ℝ ({H₂, E₂ + F₂} : Set (Matrix (Fin 3) (Fin 3) ℝ)) ∧
      Submodule.span ℝ ({H₁, E₁ + F₁} : Set (Matrix (Fin 3) (Fin 3) ℝ)) ≠
        Submodule.span ℝ ({H₂, E₂ + F₂} : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
  let G : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 0; 0, 0, 0; 0, 0, -2]
  let s : ℝ := Real.sqrt 2
  have hs2 : s * s = 2 := Real.mul_self_sqrt (by norm_num)
  let E₁ : Matrix (Fin 3) (Fin 3) ℝ := !![0, s, 0; 0, 0, s; 0, 0, 0]
  let F₁ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; s, 0, 0; 0, s, 0]
  let H₂ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0; 0, 0, -1]
  let E₂ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 0, 0; 0, 0, 0]
  let F₂ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 0; 1, 0, 0]
  have hT1 : isCartanSl2Triple G E₁ F₁ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        (norm_num [G, E₁, matBracket, Matrix.mul_apply, Fin.sum_univ_three]; try ring)
    · ext i j; fin_cases i <;> fin_cases j <;>
        (norm_num [G, F₁, matBracket, Matrix.mul_apply, Fin.sum_univ_three]; try ring)
    · ext i j; fin_cases i <;> fin_cases j <;>
        (norm_num [G, E₁, F₁, matBracket, Matrix.mul_apply, Fin.sum_univ_three]; try linarith [hs2])
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [G]
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [E₁, F₁]
  have hT2 : isCartanSl2Triple H₂ E₂ F₂ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [H₂, E₂, matBracket, Matrix.mul_apply, Fin.sum_univ_three]
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [H₂, F₂, matBracket, Matrix.mul_apply, Fin.sum_univ_three]
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [H₂, E₂, F₂, matBracket, Matrix.mul_apply, Fin.sum_univ_three]
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [H₂]
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [E₂, F₂]
  refine ⟨G, G, E₁, F₁, H₂, E₂, F₂, ⟨?_, ?_⟩, ?_, hT1, hT2, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [G]
  · simp [G, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  · intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    norm_num [G] at h00
  · exact mem_span_pair_iff.mpr ⟨1, 0, by simp⟩
  · refine mem_span_pair_iff.mpr ⟨2, 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [G, H₂]
  · intro hspan
    have hmem : E₂ + F₂ ∈ Submodule.span ℝ ({G, E₁ + F₁} : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
      rw [hspan]
      exact mem_span_pair_iff.mpr ⟨0, 1, by simp⟩
    obtain ⟨a, b, hab⟩ := mem_span_pair_iff.mp hmem
    have h02 := congr_fun (congr_fun hab 0) 2
    simp [G, E₁, F₁, E₂, F₂] at h02

end OMA.P_mo_484796

theorem OMA.solution : type_of% @OMA.S_mo_484796.main := by
  exact ⟨fun X Y Z hX hY hZ => OMA.P_mo_484796.part1_cartan_curvature X Y Z hX hY hZ,
    fun X Y hX hY hXX hYY hXY hne =>
      OMA.P_mo_484796.part2_lie_triple_iff_sl2 X Y hX hY hXX hYY hXY hne,
    OMA.P_mo_484796.part3_dim2_universal,
    ⟨OMA.P_mo_484796.part4_dim3_obstruction, OMA.P_mo_484796.part4_dim3_multiplicity⟩⟩
