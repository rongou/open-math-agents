import OMAStatements.S_mo_463264

open OMA.S_mo_463264

private def sgn (k : Fin 8) : ℤ :=
  if k = 0 then 1 else -1

private lemma inter_eq_sum (x y : Fin 8 → ℤ) :
    inter x y = ∑ k : Fin 8, sgn k * x k * y k := by
  symm
  rw [Fin.sum_univ_succ]
  unfold inter sgn
  simp [Fin.succ_ne_zero, Finset.sum_neg_distrib]
  ring

private lemma inter_comm (x y : Fin 8 → ℤ) : inter x y = inter y x := by
  simp only [inter_eq_sum]
  congr 1; ext k; ring

private lemma inter_add_left (x y z : Fin 8 → ℤ) :
    inter (x + y) z = inter x z + inter y z := by
  simp only [inter_eq_sum, Pi.add_apply, ← Finset.sum_add_distrib]
  congr 1; ext k; ring

private lemma inter_add_right (x y z : Fin 8 → ℤ) :
    inter x (y + z) = inter x y + inter x z := by
  rw [inter_comm, inter_add_left, inter_comm y x, inter_comm z x]

private lemma inter_neg_left (x y : Fin 8 → ℤ) :
    inter (-x) y = -inter x y := by
  simp only [inter_eq_sum, Pi.neg_apply, ← Finset.sum_neg_distrib]
  congr 1; ext k; ring

private lemma inter_smul_left (c : ℤ) (x y : Fin 8 → ℤ) :
    inter (c • x) y = c * inter x y := by
  simp only [inter_eq_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1; ext k; ring

private lemma inter_smul_right (c : ℤ) (x y : Fin 8 → ℤ) :
    inter x (c • y) = c * inter x y := by
  rw [inter_comm, inter_smul_left, inter_comm]

private lemma inter_sum_left {ι : Type} (s : Finset ι) (f : ι → Fin 8 → ℤ) (y : Fin 8 → ℤ) :
    inter (∑ i ∈ s, f i) y = ∑ i ∈ s, inter (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, inter_eq_sum]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, inter_add_left, ih, Finset.sum_insert ha]

private lemma inter_sum_right {ι : Type} (s : Finset ι) (x : Fin 8 → ℤ) (f : ι → Fin 8 → ℤ) :
    inter x (∑ i ∈ s, f i) = ∑ i ∈ s, inter x (f i) := by
  rw [inter_comm, inter_sum_left]
  congr 1; ext i; exact inter_comm _ _

private lemma inter_K_K : inter K K = 2 := by
  unfold inter K
  decide

private lemma sgn_sq (k : Fin 8) : sgn k * sgn k = 1 := by
  unfold sgn
  split_ifs <;> norm_num

private lemma mul_comm_nine (A B : Matrix (Fin 8) (Fin 8) ℤ)
    (h : A * B = (9 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)) :
    B * A = (9 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  let Aq : Matrix (Fin 8) (Fin 8) ℚ := A.map (Int.castRingHom ℚ)
  let Bq : Matrix (Fin 8) (Fin 8) ℚ := B.map (Int.castRingHom ℚ)
  have hAB : Aq * Bq = (9 : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ) := by
    ext i j
    have hij := congr_fun (congr_fun h i) j
    simp only [Aq, Bq, Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hij ⊢
    exact_mod_cast hij
  have hq : Aq * ((9 : ℚ)⁻¹ • Bq) = 1 := by
    rw [Matrix.mul_smul, hAB, smul_smul]
    norm_num
  have hq' : ((9 : ℚ)⁻¹ • Bq) * Aq = 1 := mul_eq_one_comm.mp hq
  have hBA : Bq * Aq = (9 : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ) := by
    have := congr_arg ((9 : ℚ) • ·) hq'
    rw [Matrix.smul_mul, smul_smul] at this
    simpa using this
  ext i j
  have hij := congr_fun (congr_fun hBA i) j
  simp only [Aq, Bq, Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hij ⊢
  exact_mod_cast hij

private def dvec : Fin 8 → ℤ :=
  Fin.cons 1 (fun _ : Fin 7 => -9)

theorem OMA.solution : type_of% @OMA.S_mo_463264.main := by
  intro E hE horth
  set V : Fin 8 → ℤ := -K + ∑ i : Fin 7, E i with hV_def
  have hVE : ∀ j : Fin 7, inter V (E j) = 0 := by
    intro j
    rw [hV_def, inter_add_left, inter_neg_left, inter_sum_left]
    rw [inter_comm K (E j), (hE j).2]
    rw [Finset.sum_eq_single j]
    · rw [(hE j).1]; ring
    · intro i _ hij; exact horth i j hij
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hVV : inter V V = 9 := by
    have hVV' : inter V V = -inter K V + ∑ i : Fin 7, inter (E i) V := by
      rw [hV_def, inter_add_left, inter_neg_left, inter_sum_left]
    have hsum0 : ∑ i : Fin 7, inter (E i) V = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [inter_comm]; exact hVE i
    have hKV : inter K V = -9 := by
      rw [hV_def, inter_add_right, inter_comm K (-K), inter_neg_left, inter_K_K, inter_sum_right]
      have hsum : ∑ i : Fin 7, inter K (E i) = -7 := by
        have : ∀ i : Fin 7, inter K (E i) = -1 := fun i => by
          rw [inter_comm]; exact (hE i).2
        simp [this]
      rw [hsum]; ring
    linarith
  let row : Fin 8 → Fin 8 → ℤ := Fin.cons V E
  let N : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of row
  let J : Matrix (Fin 8) (Fin 8) ℤ := Matrix.diagonal sgn
  let D' : Matrix (Fin 8) (Fin 8) ℤ := Matrix.diagonal dvec
  have hND : N * (J * N.transpose * D') = (9 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
    ext r c
    rw [Matrix.mul_apply]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.mul_diagonal, Matrix.diagonal_mul, N, J, D', Matrix.of_apply, Matrix.transpose_apply]
    have h1 : ∑ x : Fin 8, row r x * (sgn x * row c x * dvec c) =
        inter (row r) (row c) * dvec c := by
      rw [inter_eq_sum, Finset.sum_mul]
      congr 1; ext x; ring
    rw [h1]
    refine Fin.cases ?_ ?_ r <;> refine Fin.cases ?_ ?_ c
    · simp [row, dvec, hVV]
    · intro j; simp [row, hVE j, (Fin.succ_ne_zero j).symm]
    · intro i; simp [row, inter_comm (E i) V, hVE i]
    · intro i j
      by_cases hij : i = j
      · subst hij; simp [row, dvec, (hE i).1]
      · simp [row, horth j i (Ne.symm hij), Ne.symm hij]
  have hDN : (J * N.transpose * D') * N = (9 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) :=
    mul_comm_nine N (J * N.transpose * D') hND
  have hdiv : ∀ k : Fin 8, (3 : ℤ) ∣ V k := by
    intro k
    have hk := congr_fun (congr_fun hDN k) k
    rw [Matrix.mul_apply] at hk
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
      Matrix.mul_diagonal, Matrix.diagonal_mul, N, J, D', Matrix.of_apply,
      Matrix.transpose_apply] at hk
    rw [Fin.sum_univ_succ] at hk
    simp only [row, dvec, Fin.cons_zero, Fin.cons_succ] at hk
    have h9 : (9 : ℤ) ∣ sgn k * V k * V k := by
      refine ⟨1 + sgn k * ∑ i : Fin 7, E i k * E i k, ?_⟩
      have hsum : ∑ i : Fin 7, sgn k * E i k * (-9) * E i k =
          -9 * (sgn k * ∑ i : Fin 7, E i k * E i k) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        congr 1; ext i; ring
      linarith
    have h9' : (9 : ℤ) ∣ V k * V k := by
      rcases h9 with ⟨m, hm⟩
      refine ⟨sgn k * m, ?_⟩
      have := congr_arg (sgn k * ·) hm
      have hs := sgn_sq k
      nlinarith
    have h3 : (3 : ℤ) ∣ V k * V k := dvd_trans ⟨3, by norm_num⟩ h9'
    exact Int.prime_three.dvd_or_dvd h3 |>.elim id id
  let H : Fin 8 → ℤ := fun k => V k / 3
  have h3H : (3 : ℤ) • H = V := by
    ext k
    simp only [H, Pi.smul_apply, smul_eq_mul]
    exact Int.mul_ediv_cancel' (hdiv k)
  have hHH : inter H H = 1 := by
    have h : 9 * inter H H = 9 := by
      calc 9 * inter H H = inter ((3 : ℤ) • H) ((3 : ℤ) • H) := by
            rw [inter_smul_left, inter_smul_right]; ring
        _ = inter V V := by rw [h3H]
        _ = 9 := hVV
    linarith
  have hHE : ∀ i : Fin 7, inter H (E i) = 0 := by
    intro i
    have h : 3 * inter H (E i) = 0 := by
      calc 3 * inter H (E i) = inter ((3 : ℤ) • H) (E i) := by rw [inter_smul_left]
        _ = inter V (E i) := by rw [h3H]
        _ = 0 := hVE i
    linarith
  have hexpand : ∀ x : Fin 8 → ℤ,
      x = inter x H • H - ∑ i : Fin 7, inter x (E i) • E i := by
    intro x
    let rowM : Fin 8 → Fin 8 → ℤ := Fin.cons H E
    let M : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of rowM
    have hM1 : M * (J * M.transpose * J) = 1 := by
      ext r c
      rw [Matrix.mul_apply]
      simp only [Matrix.one_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        M, J, Matrix.of_apply, Matrix.transpose_apply]
      have h1 : ∑ l : Fin 8, rowM r l * (sgn l * rowM c l * sgn c) =
          inter (rowM r) (rowM c) * sgn c := by
        rw [inter_eq_sum, Finset.sum_mul]
        congr 1; ext l; ring
      rw [h1]
      refine Fin.cases ?_ ?_ r <;> refine Fin.cases ?_ ?_ c
      · simp [rowM, sgn, hHH]
      · intro j; simp [rowM, hHE j, (Fin.succ_ne_zero j).symm]
      · intro i; simp [rowM, inter_comm (E i) H, hHE i]
      · intro i j
        by_cases hij : i = j
        · subst hij; simp [rowM, sgn, (hE i).1]
        · simp [rowM, horth j i (Ne.symm hij), Ne.symm hij]
    have hM2 : (J * M.transpose * J) * M = 1 := mul_eq_one_comm.mp hM1
    have hM2_entry : ∀ k l : Fin 8,
        ((J * M.transpose * J) * M) k l = ∑ r : Fin 8, sgn k * rowM r k * sgn r * rowM r l := by
      intro k l
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, M, J, Matrix.of_apply,
        Matrix.transpose_apply]
    ext k
    let y : Fin 8 → ℤ := fun i => sgn i * x i
    have hk := congr_fun (congr_arg (fun A : Matrix (Fin 8) (Fin 8) ℤ => A.mulVec y) hM2) k
    rw [Matrix.one_mulVec] at hk
    simp only [Matrix.mulVec, dotProduct, hM2_entry, y] at hk
    have hkey : ∑ l : Fin 8, (∑ r : Fin 8, sgn k * rowM r k * sgn r * rowM r l) * (sgn l * x l) =
        sgn k * (inter x H * H k - ∑ i : Fin 7, inter x (E i) * E i k) := by
      calc ∑ l : Fin 8, (∑ r : Fin 8, sgn k * rowM r k * sgn r * rowM r l) * (sgn l * x l)
          = ∑ r : Fin 8, sgn k * (sgn r * inter x (rowM r) * rowM r k) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            congr 1; ext r
            rw [inter_eq_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            congr 1; ext l; ring
        _ = sgn k * ∑ r : Fin 8, sgn r * inter x (rowM r) * rowM r k := by
            rw [Finset.mul_sum]
        _ = sgn k * (inter x H * H k - ∑ i : Fin 7, inter x (E i) * E i k) := by
            congr 1
            rw [Fin.sum_univ_succ]
            simp only [rowM, sgn, ↓reduceIte, one_mul, Fin.cons_zero, Fin.cons_succ,
              Fin.succ_ne_zero, neg_mul, Finset.sum_neg_distrib]
            ring
    rw [hkey] at hk
    have hmul := congr_arg (sgn k * ·) hk
    have hs := sgn_sq k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    nlinarith
  refine ⟨H, ⟨h3H, hHH, hHE, hexpand⟩, ?_⟩
  intro H' hH'
  ext k
  have h1 := congr_fun hH'.1 k
  have h2 := congr_fun h3H k
  simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
  linarith
